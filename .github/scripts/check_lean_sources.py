#!/usr/bin/env python3
"""Conservative source scan; compiled axiom inventories remain authoritative."""

from pathlib import Path
import re
import subprocess
import sys


CHAR_LITERAL = re.compile(r"'(?:[^'\\]|\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[\\\"'rnt]))'")
RAW_STRING_START = re.compile(r'r(#{0,})"')


def code_only(source):
    """Mask literals and nested Lean comments while preserving line numbers."""
    result = list(source)
    depth = 0
    quoted = False
    i = 0
    while i < len(source):
        start = i
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif quoted:
            if source[i] == "\\":
                i += min(2, len(source) - i)
            else:
                quoted = source[i] != '"'
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        elif source[i] == "'" and (literal := CHAR_LITERAL.match(source, i)):
            i = literal.end()
        elif source[i] == "r" and (literal := RAW_STRING_START.match(source, i)):
            closing = '"' + literal.group(1)
            end = source.find(closing, literal.end())
            i = len(source) if end == -1 else end + len(closing)
        elif source[i] == '"':
            quoted = True
            i += 1
        else:
            i += 1
            continue
        for j in range(start, i):
            if result[j] != "\n":
                result[j] = " "
    return "".join(result)


def main():
    files = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"])
    failed = False
    count = 0
    for name in files.decode().split("\0"):
        if not name:
            continue
        path = Path(name)
        if path.parts[0] == "sources" or ".lake" in path.parts:
            continue
        count += 1
        code = code_only(path.read_text(encoding="utf-8"))
        for match in re.finditer(r"\b(sorry|admit|native_decide|axiom)\b", code):
            line = code.count("\n", 0, match.start()) + 1
            print(f"{name}:{line}: forbidden proof token: {match.group()}")
            failed = True
    print(f"Scanned {count} project Lean files (excluding sources/ and .lake/).")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())

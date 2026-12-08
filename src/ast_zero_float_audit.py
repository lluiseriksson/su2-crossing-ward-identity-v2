#!/usr/bin/env python3
"""AST Zero-Float Audit for ARR-2026-3B7MWNSJS18TYAA4 v2.

Walks the AST of exact verification and test modules to guarantee zero floating-point
literals, zero float() casts, zero numpy/scipy imports, and zero .evalf()/N() calls.
"""
from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TARGET_FILES = [
    ROOT / "src" / "exact_verify.py",
    ROOT / "tests" / "test_su2_crossing_ward.py",
]

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex", "evalf", "N", "isclose"}


def audit_file(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path.name}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORTS:
                    errors.append(f"{path.name}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in FORBIDDEN_IMPORTS:
                errors.append(f"{path.name}:{node.lineno}: forbidden import from '{node.module}'")
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in FORBIDDEN_CALLS:
                errors.append(f"{path.name}:{node.lineno}: forbidden call '{func.id}()'")
            elif isinstance(func, ast.Attribute) and func.attr in FORBIDDEN_CALLS:
                errors.append(f"{path.name}:{node.lineno}: forbidden attribute call '.{func.attr}()'")
    return errors


def main() -> int:
    all_errors: list[str] = []
    for path in TARGET_FILES:
        if not path.is_file():
            all_errors.append(f"Missing target file: {path}")
            continue
        all_errors.extend(audit_file(path))
    if all_errors:
        for err in all_errors:
            print(f"ZERO-FLOAT AUDIT FAIL: {err}", file=sys.stderr)
        return 1
    print(f"ZERO-FLOAT AST AUDIT PASSED ({len(TARGET_FILES)} files, 0 floats, 0 forbidden calls)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

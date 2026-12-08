#!/usr/bin/env python3
"""AST zero-float audit for ARR-2025-1D8QJ84MY09CNBJ8 (v2).
Verifies that all exact algebraic verification modules under src/ and tests/
contain strictly zero floating-point literals, float() calls, or floating-point
numerical libraries (numpy, scipy, math).
"""
from __future__ import annotations
import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"{path}:{node.lineno}: floating/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import from '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                violations.append(f"{path}:{node.lineno}: forbidden floating evaluation '.{node.func.attr}()'")
    return violations


def run_audit(root: pathlib.Path | None = None) -> list[str]:
    if root is None:
        root = pathlib.Path(__file__).resolve().parent.parent
    targets: list[pathlib.Path] = []
    for sub in ("src", "tests"):
        d = root / sub
        if d.exists():
            targets.extend(sorted(d.glob("*.py")))
    all_violations: list[str] = []
    for f in targets:
        all_violations.extend(audit_file(f))
    return all_violations


def main() -> int:
    violations = run_audit()
    if violations:
        print("ZERO-FLOAT AST AUDIT FAILED:")
        for v in violations:
            print("  -", v)
        return 1
    print("ZERO-FLOAT AST AUDIT PASSED: 0 floating-point literals, calls, or imports in src/ and tests/.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

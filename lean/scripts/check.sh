#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p verification
lake build 2>&1 | tee verification/build.log
lake env lean Audit.lean 2>&1 | tee verification/axiom_audit.log

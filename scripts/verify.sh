#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake build
lake env lean scripts/audit.lean
lake env leanchecker Solution

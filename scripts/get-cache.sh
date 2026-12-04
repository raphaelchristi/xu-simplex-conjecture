#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
modules=$(awk '/^public import Mathlib\./ {print $3}' ./*.lean | sort -u)
# Mathlib module names are individual whitespace-free arguments.
lake exe cache get $modules

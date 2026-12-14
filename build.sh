#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
./scripts/lakew build
./scripts/lakew env lean Audit.lean

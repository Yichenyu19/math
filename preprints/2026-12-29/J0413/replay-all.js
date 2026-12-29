'use strict';

// Reproduce four exact interval checks and the strict equality replay.
// Run from any current directory; no network or packages are used.
const path = require('node:path');
const fs = require('node:fs');
const { spawnSync } = require('node:child_process');
const { deepStrictEqual } = require('node:assert/strict');
const expected = JSON.parse(fs.readFileSync(path.join(__dirname, 'expected.json'), 'utf8'));
for (const [script, target] of Object.entries(expected)) {
  const child = spawnSync(process.execPath, [path.join(__dirname, script)], {
    encoding: 'utf8', timeout: 120000, maxBuffer: 1024 * 1024
  });
  if (child.error) throw child.error;
  if (child.status !== 0) {
    throw Error(script + ' failed: ' + child.stderr);
  }
  const actual = JSON.parse(child.stdout);
  deepStrictEqual(actual, target, script + ' result differs from expected replay');
  console.log('PASS: ' + script + ' ' + JSON.stringify(actual));
}
console.log('PASS: all four exact interval verifiers and both strict guard replays');

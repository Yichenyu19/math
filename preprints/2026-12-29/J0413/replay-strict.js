'use strict';

// Apply the strict guards to the two exact, non-standalone input variants.
// The verifier checks that each guard is replaced exactly once.
const fs = require('node:fs');
const path = require('node:path');
const read = name => fs.readFileSync(path.join(__dirname, name), 'utf8');
const replay = Function(
  read('strict-verifier.js') + '\nreturn replayPakEqualityStrict;'
)();
const result = replay(read('strict-right-input.js'), read('strict-monotone-input.js'));
console.log(JSON.stringify(result, null, 2));

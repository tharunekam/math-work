"use strict";
const fs = require('node:fs');
const repair = function(s){const a="theorem positive_of_witness", b="      simp [weight, on]";if(!s.includes(a)||!s.includes(b))throw Error("unexpected omission source");const helper="private theorem andParts {a b : Bool} (accepted : (a && b) = true) : a = true ∧ b = true := by\n  cases a <;> cases b <;> simp_all\n\n";return s.replace(a,helper+a).replace(b,b+" <;> omega").replace(/\buniverse\b/g,"candidateSites").replace(/Bool\.and_eq_true\.mp/g,"_root_.OMA.Erdos142.Omission.andParts");};
fs.writeFileSync(process.argv[3],repair(fs.readFileSync(process.argv[2],'utf8')));

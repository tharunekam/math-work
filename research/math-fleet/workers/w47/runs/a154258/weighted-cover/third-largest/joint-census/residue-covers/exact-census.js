#!/usr/bin/env node
"use strict";
const fs = require("node:fs");
const {residueCover, classifyCovers} = require("./residue-cover-lib.js");
const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const census = classifyCovers(input.tuples, residueCover, new Map());
process.stdout.write(JSON.stringify(census)+"\n");

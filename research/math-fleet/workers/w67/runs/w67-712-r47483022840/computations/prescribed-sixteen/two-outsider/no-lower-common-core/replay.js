"use strict";
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const {run172Word,extensionCounter}=require('./terminal'),raw=fs.readFileSync(path.join(__dirname,'E172.txt'),'utf8'),r=require('./receipt.json');
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),r.regen.hash);
const s={},hist={},checker=extensionCounter();
for(const line of raw.trim().split('\n')){const [w,z,D]=line.split(' '),v=run172Word(w,+z,+D,checker),t=s[v[0]]??=[0,0,0,0,0];t[0]++;for(let i=1;i<5;i++)t[i]+=v[i];hist[v[1]]=(hist[v[1]]||0)+1;}
assert.deepEqual({s,hist},r.score);console.log(JSON.stringify({s,hist}));

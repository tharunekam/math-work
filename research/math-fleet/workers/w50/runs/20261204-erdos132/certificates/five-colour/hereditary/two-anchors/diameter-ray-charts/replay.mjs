import {readFileSync} from 'node:fs';
import {rayPairs} from './pairs.mjs';
const gcd=(a,b)=>b?gcd(b,a%b):a;
const wanted=JSON.parse(readFileSync(new URL('./primitive-conductors.json',import.meta.url),'utf8'));
let out=[];for(let m=3;m<=360;m++){const s=rayPairs(m).survivors.filter(([a,b])=>gcd(m,gcd(a,b))===1);if(!s.length)continue;const other=s.filter(([a,b])=>m/gcd(m,Math.abs(a-b))!==2);out.push({m,primitive_pairs:s.length,right:s.length-other.length,other});}
if(JSON.stringify(out)!==JSON.stringify(wanted))throw Error('primitive conductors mismatch');
const cubic=JSON.parse(readFileSync(new URL('./three-primary.json',import.meta.url),'utf8'));
for(const row of cubic)if(JSON.stringify(rayPairs(row.m))!==JSON.stringify(row))throw Error('cubic mismatch');
console.log('Every modulus 3 through 360 and six powers of three checked.');

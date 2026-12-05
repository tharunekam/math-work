// Replay an overfull pencil found after mandatory memberships were updated.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {testTwoHosts} from '../test-two-host-pencils.mjs';
import {verifyTwoHostPencil} from '../verify-two-host-pencil.mjs';
const [geom,flagsFile,firstFile,rowFile]=process.argv.slice(2);
const N=2187,g=readFileSync(geom),native=new Int16Array(N);
for(let i=0;i<N;i++)native[i]=g.readInt16LE(2*i);
const A=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
for(let i=0;i<N;i++)for(let j=0;j<N;j++)A[i*N+j]=(i+j)%3+3*A[(i/3|0)*N+(j/3|0)];
const add=(x,y)=>A[N*x+y];for(let d=0;d<N;d++){opp[d]=add(d,d);rep[d]=Math.min(d,opp[d]);}
const sub=(x,y)=>add(x,opp[y]),flags=readFileSync(flagsFile),primary=readFileSync(firstFile,'utf8').trim().split('\n').map(l=>l.split(/\s+/).map(Number));
const row=JSON.parse(readFileSync(rowFile)),arg={N,native,flags,primary,secondary:row.table,extra:[],add,sub,opp,rep};
const witness=testTwoHosts(arg);assert.equal(witness.reason,'capacity');verifyTwoHostPencil({...arg,witness});
console.log(JSON.stringify(witness));

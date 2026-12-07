"use strict";

// Reconstruct the witness from the registered initial state, independently
// of the search. Trial division proves primality at these exact integers.
const primes=[47,103,127,151,383,751,823,1531,3061,3967,4831,5503,6007,6121,7933,8191,9661,12241,131071,391711,524287,783421,1015423,1048447,1048573,1397761,1685503,2795521,4194271,5591041,6267367,8123383,33554167,49209343,200555743,1073733343,1604445943,2147477503,2147483647,11450451967,137422045183,1099376361463,8795010891703,35184094183423,70368542818303,841191754563583];
function primeByTrial(p) {
  if (!Number.isSafeInteger(p) || p < 2) return false;
  if (p%2===0) return p===2;
  for(let d=3;d*d<=p;d+=2) if(p%d===0) return false;
  return true;
}
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function product(xs) {return xs.reduce((a,b)=>a*BigInt(b),1n);}
function inspect(s) {
  const B=6n * 3n**BigInt(s.c) * product(s.X);
  if (s.D>=B) throw Error("Terminal prefix at "+s.b);
  const g=gcd(s.D,B);
  return {twiceK:String(B),reduced_ratio:[String(s.D/g),String(B/g)],positive_deficit:String(B-s.D)};
}
let state={l:46,b:43,c:2,D:2n**24n,X:[13,19,31,43]},rows=[];
const initial=inspect(state);
for(const p of primes) {
  if(!primeByTrial(p) || !(state.b<p) || state.l===0 || [23,137,547].includes(p)) throw Error("Guard failed");
  let u=BigInt(p)+1n,k=0,j=0;
  while(u%2n===0n){k++;u/=2n;}
  while(u%3n===0n){j++;u/=3n;}
  if(k<1||j>state.c)throw Error("Power budget");
  const used=[],unused=[];
  for(const x of state.X) if(u%BigInt(x)===0n){used.push(x);u/=BigInt(x)}else unused.push(x);
  if(u!==1n || 2n**BigInt(k)*3n**BigInt(j)*product(used)!==BigInt(p)+1n)throw Error("Invalid exact product");
  const previous=state;
  state={l:state.l-1,b:p,c:state.c-j,D:state.D<<BigInt(k),X:[...unused,p]};
  const audit=inspect(state);
  const a=inspect(previous).reduced_ratio.map(BigInt), b=audit.reduced_ratio.map(BigInt);
  if(a[0]*(BigInt(p)+1n)*b[1]!==a[1]*BigInt(p)*b[0]) throw Error("Ratio evolution");
  rows.push({p,k,j,used,remaining:state.l,scale:String(state.D),threes:state.c,support:state.X,...audit});
}
if(rows.length!==46 || state.l!==0 || state.c!==0) throw Error("Did not exhaust the entire registered fuel");
console.log(JSON.stringify({claim:"All 46 increasing arithmetic transitions preserve the strict nonterminal inequality D < 2K, including at level zero. No cutoff or price assertion.",initial,steps:rows,terminalAtAnyPrefix:false,final:inspect(state)},null,2));

import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function fullRankProbability(data){
 const groups=new Map;for(const [i,p] of data.oddPrimes.entries()){
  const v=data.shapes.reduce((w,s,k)=>w|(Number(s.primes.includes(p))<<k),0);groups.set(v,(groups.get(v)||1n)*BigInt(p+1));
 }
 const pairs=[...groups].sort(([a],[b])=>a-b),n=pairs.length,suffix=Array(n+1).fill(1n);
 for(let i=n-1;i>=0;i--)suffix[i]=suffix[i+1]*pairs[i][1];
 let nodes=0;
 function count(i,rank,basis){
  nodes++;if(rank===11)return suffix[i];if(rank+n-i<11)return 0n;
  let [v,weight]=pairs[i];for(let j=10;j>=0&&v;j--)if(v&(1<<j)){if(basis[j])v^=basis[j];else break;}
  if(!v)return weight*count(i+1,rank,basis);
  const k=31-Math.clz32(v),off=count(i+1,rank,basis);basis[k]=v;
  const on=count(i+1,rank+1,basis);basis[k]=0;
  return off+(weight-1n)*on;
 }
 const good=count(0,0,Array(11).fill(0)),total=suffix[0];return {groups:n,nodes,good:String(good),total:String(total),bad:String(total-good)};
}
const d=JSON.parse(readFileSync(new URL('./twist-signs.json',import.meta.url),'utf8'));
const r=fullRankProbability(d);
assert.deepEqual(r,{"groups":21,"nodes":622030,"good":"59249245343638250439463387619065370462491252053870248988444150726187286314","total":"59275785350888056352196967682183194557697875064368163203317760000000000000","bad":"26540007249805912733580063117824095206623010497914214873609273812713686"});
console.log(JSON.stringify(r));

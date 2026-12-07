import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
function maskedTwenty() {
  const table=new Uint8Array(1<<20);
  const populations=new Uint8Array(1<<20);
  for(let m=1;m<table.length;m++){
    populations[m]=populations[m>>1]+(m&1);
    let start=0,step=0;
    for(let d=1;3*d<20;d++){
      const ends=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));
      if(ends){start=ends&-ends;step=d;break;}
    }
    if(!start){table[m]=populations[m];continue;}
    table[m]=Math.max(...[0,1,2,3].map(i=>table[m^(start<<(i*step))]));
  }
  return table;
}
function wordsAtKey(key,table,caps,budget=2400) {
  const rules=Array.from({length:45},(_,j)=>Array.from(
    {length:Math.min(Math.floor(j/2),44-j)},(_,i)=>{
      const d=i+1;
      return [[0,1,2].reduce((m,k)=>m|(1n<<BigInt(j-d*k)),0n),1n<<BigInt(j+d)];
    }));
  const flags=Array.from({length:46},(_,j)=>1n<<BigInt(j));
  const lows=flags.map(b=>b-1n);
  function advance(w,j,b) {
    for(const [test,drop] of rules[j])if((test&w)===test)b|=drop;
    return b;
  }
  function score(n,m) {
    const full=Math.floor(n/20), rem=n%20;
    let front=0,back=0,z=m;
    for(let i=0;i<full;i++){front+=table[Number(z&lows[20])];z>>=20n;}
    if(rem)front+=table[Number(z&lows[rem])];
    z=m;
    if(rem){back+=table[Number(z&lows[rem])];z>>=BigInt(rem);}
    for(let i=0;i<full;i++){back+=table[Number(z&lows[20])];z>>=20n;}
    return Math.min(front,back);
  }
  const found=[];let words=0,visits=0;
  // A leaf records an ordinary-kernel evaluation; inner nodes use the original split theorem.
  function visit(j,past,banned,need){
    visits++;
    if(need===0){words++;found.push(past);return [71,1,0];}
    const n=45-j;
    if(!n||caps[n]<need||score(n,lows[n]^(banned>>BigInt(j)&lows[n]))<need)return [1,1,0];
    const off=visit(j+1,past,banned,need);
    let cost=off[0]+1,leaves=off[1],joins=off[2]+1;
    if(!(banned&flags[j])){
      const w=past|flags[j],on=visit(j+1,w,advance(w,j,banned),need-1);
      cost+=on[0];leaves+=on[1];joins+=on[2];
    }
    return cost>budget ? [cost,leaves,joins] : [cost,1,0];
  }
  let banned=0n,points=0;
  for(let j=0;j<12;j++) if(BigInt(key)&flags[j]){banned=advance(BigInt(key),j,banned);points++;}
  const [weight,ground,joins]=visit(12,BigInt(key),banned,21-points);
  return found;
}
function prepareRight(table) {
  const flags=Array.from({length:46},(_,j)=>1n<<BigInt(j));
  const low=flags.map(x=>x-1n), masks=[];
  const fixed=[], same=Array.from({length:45},()=>[]);
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    if(sites[3]<45)continue;
    const left=sites.filter(i=>i<45).reduce((m,i)=>m|flags[i],0n);
    const right=sites.filter(i=>i>=45).map(i=>i-45);
    const last=right.at(-1),pivot=right.at(-2),earlier=right.slice(0,-2).reduce((m,i)=>m|flags[i],0n);
    const row={left,pivot,earlier,drop:flags[last]};
    if(!left)same[pivot].push(row);
    else fixed.push(row);
  }
  function score(n,available) {
    if(n<=20)return table[Number(available)];
    let a=table[Number(available&low[20])], b=table[Number(available>>BigInt(n-20))];
    if(n<=40)return Math.min(a+table[Number(available>>20n)],b+table[Number(available&low[n-20])]);
    a+=table[Number((available>>20n)&low[20])]+table[Number(available>>40n)];
    b+=table[Number(available&low[n-40])]+table[Number((available>>BigInt(n-40))&low[20])];
    return Math.min(a,b);
  }
  return function verify(leftWord,minimum=20) {
    let blocked=0n;
    const active=same.map(rows=>rows.slice());
    for(const row of fixed)if((leftWord&row.left)===row.left){
      if(row.pivot===undefined)blocked|=row.drop;
      else active[row.pivot].push(row);
    }
    let nodes=0,terminal=0,upperCuts=0,forced=0;
    function search(j,on,ban,need) {
      nodes++;
      if(need===0)return on;
      const n=45-j;
      if(!n||score(n,(ban>>BigInt(j))^low[n])<need){terminal++;upperCuts++;return null;}
      if(ban&flags[j]){forced++;return search(j+1,on,ban,need);}
      let projected=ban;
      for(const r of active[j])if((on&r.earlier)===r.earlier)projected|=r.drop;
      const included=search(j+1,on|flags[j],projected,need-1);
      return included??search(j+1,on,ban,need);
    }
    const counterexample=search(0,0n,blocked,minimum);
    return {nodes,terminal,upperCuts,forced,counterexample:counterexample?.toString()??null};
  }
}

const expected=JSON.parse(readFileSync(new URL("./physical-continuations.json",import.meta.url),"utf8"));
const caps=JSON.parse(readFileSync(new URL("../../checker/forward-capacities-45.json",import.meta.url),"utf8")).capacities;
const table=maskedTwenty(),verify=prepareRight(table);
for(const entry of expected.per_key){
  const words=wordsAtKey(entry.key,table,caps);
  const stat={key:entry.key,words:words.length,nodes:0,terminal:0,forced:0,root_closed:0,
    max_nodes:0,max_word:"",opposite_threshold:20};
  for(const word of words){
    const r=verify(word);
    assert.equal(r.counterexample,null);
    stat.nodes+=r.nodes;stat.terminal+=r.terminal;stat.forced+=r.forced;
    stat.root_closed+=Number(r.nodes===1);
    if(r.nodes>stat.max_nodes){stat.max_nodes=r.nodes;stat.max_word=String(word);}
  }
  assert.deepEqual(stat,entry);
}
console.log(JSON.stringify(expected.totals));

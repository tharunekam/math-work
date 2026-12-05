import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const recurrent = process.argv.includes('--recurrent');
const filename = recurrent ? 'recurrent.json' : 'run-certificate.json';
const certificate = JSON.parse(readFileSync(new URL(filename,import.meta.url)));
const width = recurrent ? 52 : 58;
if (recurrent) assert.equal(certificate.width,width);
const next=Array.from({length:1024},(_,mask)=>Array.from({length:10},(_,d)=>{
  let reached=0;
  for(let a=0;a<10;a++){
    for(let b=0;b<10;b++){
      if((mask&(1<<a)) && Math.abs(a-b)===d) reached|=1<<b;
    }
  }
  return reached;
}));
function walk(w, state=1023){
  for(const d of w){
    state=next[state][Number(d)];
    if(!state) break;
  }
  return state;
}
function triangle(x){return x*(x+1n)/2n;}
function failedOffset(start,q){
  let y=triangle(start);
  for(let s=0;s<width;s++){
    if(!walk(String(y%q))) return s;
    y+=start+BigInt(s)+1n;
  }
  return -1;
}
const small=100000;
const legal=Array.from({length:small},(_,i)=>!!walk(String(i)));
let starts=[];
let tail=0;
for(let j=0;j<2*small+width-1;j++){
  if(legal[(j*(j+1)/2)%small]) tail++;
  else tail=0;
  if(tail>=width) starts.push(BigInt(j+1-width));
}
function fraction(s){
  let [n,d='1']=s.split('/');
  return [BigInt(n),BigInt(d)];
}
function evaluate([a,b],q){
  const [an,ad]=fraction(a), [bn,bd]=fraction(b);
  const n=an*q*bd+bn*ad, d=ad*bd;
  assert.equal(n%d,0n);
  return n/d;
}
const templates=certificate.templates;
for(let t=5;t<=43;t++){
  assert.equal(starts.length,certificate.initial_lift_counts[String(t)]);
  const q=10n**BigInt(t);
  if(t>=42){
    const expected=templates[t%2].map(row=>String(evaluate(row,q))).sort();
    assert.deepEqual(starts.map(String).sort(),expected);
  }
  if(t<43){
    const newStarts=[];
    for(const old of starts) for(let digit=0n;digit<10n;digit++){
      const j=old+digit*2n*q;
      if(failedOffset(j,10n*q)<0) newStarts.push(j);
    }
    starts=newStarts;
  }
}
let retained=0, excluded=0;
for(const t of [42,43]){
  const q=10n**BigInt(t);
  const after=templates[(t+1)%2];
  const afterByValue=new Map(after.map(row=>[String(evaluate(row,10n*q)),row]));
  for(const row of templates[t%2]){
    for(let h=0n;h<10n;h++){
      const successor=Q=>evaluate(row,Q)+2n*h*Q;
      const j=successor(q);
      const match=afterByValue.get(String(j));
      if(match){
        // Equality at two distinct sizes identifies affine expressions.
        assert.equal(successor(100n*q),evaluate(match,1000n*q));
        retained++;
        continue;
      }
      const s=failedOffset(j,10n*q);
      assert(s>=0);
      const y0=String(triangle(j+BigInt(s))%(10n*q)).padStart(t+1,'0');
      const high=y0.slice(0,10), middle=y0.slice(10,-10), low=y0.slice(-10);
      const digit=middle.slice(0,1);
      assert(middle.length>0 && middle===digit.repeat(middle.length));
      const state=walk(high+middle);
      assert.equal(walk(digit.repeat(2),state),state);
      assert.equal(walk(low,state),0);
      // The following quotient is quadratic divided by Q. Three collinear
      // values in Q cancel its reciprocal term; integral increments then persist.
      const z=[];
      for(let i=0;i<=2;i++){
        const Q=q*100n**BigInt(i);
        const w=BigInt(high+middle+digit.repeat(2*i)+low);
        assert(0n<=w && w<10n*Q);
        const diff=triangle(successor(Q)+BigInt(s))-w;
        assert.equal(diff%(10n*Q),0n);
        z.push(diff/(10n*Q));
      }
      assert.equal(z[2]-z[1],100n*(z[1]-z[0]));
      excluded++;
    }
  }
}
assert.equal(retained,certificate.retained_transitions);
assert.equal(excluded,certificate.symbolically_rejected_transitions);
const original = recurrent ? JSON.parse(readFileSync(new URL('run-certificate.json',import.meta.url))) : certificate;
assert.equal(original.witnesses.length,57);
for(const [k,r] of original.witnesses.entries()){
  assert.equal(r.index,787+k);
  assert(Number(r.preimage[0])>0);
  const w=[...r.preimage].map(Number);
  const value=BigInt(w.slice(1).map((d,i)=>Math.abs(d-w[i])).join(''));
  assert.equal(value,triangle(BigInt(r.index)));
}
if (recurrent) {
  const possible = [787,788,789,790,791,792];
  for (const labels of Object.values(templates)) {
    const fixed = [];
    for (const [a,b] of labels) {
      const [an,ad] = fraction(a), [bn,bd] = fraction(b);
      assert(ad>0n && bd>0n && an>=0n && an<=2n*ad);
      assert(bn>=-844n*bd && bn<=844n*bd);
      if (an===0n) { assert.equal(bd,1n); fixed.push(Number(bn)); }
    }
    assert.deepEqual(fixed.sort((a,b)=>a-b),possible);
  }
  assert.deepEqual(certificate.exact_starts,possible);
  assert.deepEqual(certificate.unique_maximal_run,[787,843]);
  assert.equal(walk(String(triangle(786n))),0);
  assert.equal(walk(String(triangle(844n))),0);
  const offsets = certificate.family.map(row=>row.offset);
  assert.deepEqual(offsets,Array.from({length:51},(_,s)=>s));
  for (const {offset,head,blocks} of certificate.family) {
    assert(/^[1-9][0-9]*$/.test(head));
    assert.equal(blocks.length,4);
    let state = walk(head);
    for (const [digit,tail] of blocks) {
      assert(/^[0-9]$/.test(digit) && /^[0-9]{6}$/.test(tail));
      state = walk(digit.repeat(18),state);
      assert.equal(walk(digit.repeat(2),state),state);
      state = walk(tail,state);
    }
    assert(state);
    function index(k) {
      const x = 10n**BigInt(k);
      return (1000n*x*x+500n*x)/3n-11n+BigInt(offset);
    }
    for (let k=4;k<24;k+=2) assert(walk(String(triangle(index(k)))));
    // The formula encoded in four width-k blocks has degree at most four in 10^k.
    for (const k of [24,26,28,30,32]) {
      const word = head+blocks.map(([d,tail])=>d.repeat(k-6)+tail).join('');
      assert.equal(BigInt(word),triangle(index(k)));
    }
  }
}
process.stdout.write(JSON.stringify({width,finite_layers:[5,43],templates:[templates[0].length,templates[1].length],excluded,retained,consecutive_witnesses:57})+'\n');

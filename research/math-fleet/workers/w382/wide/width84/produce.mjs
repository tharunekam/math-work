import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {dualCertificate,geometricRows} from '../../forest/compress_duals.mjs';
import {verifyDomain} from './enumerate.mjs';

function makeIntegerCover(rows) {
  const mask=(1<<21)-1,table=new Uint8Array(1<<16);
  for(let i=1;i<table.length;i++)table[i]=table[i>>>1]+(i&1);
  const pc=x=>table[x&65535]+table[x>>>16];
  const shapes=rows.map(row=>{
    let limbs=[0,0,0,0];for(const pos of row.points)limbs[Math.floor(pos/21)]|=1<<(pos%21);
    return [...limbs,row.capacity];
  });
  return function cover(word,population,onLo=0,onHi=0,offLo=0,offHi=0,hint={}) {
    const lo=word%2**21,hi=Math.floor(word/2**21);
    const pos=[],cost=new Int16Array(rows.length);let forcedLo=0,forcedHi=0;
    for(let i=0;i<shapes.length;i++){
      const s=shapes[i],v=s[4]-pc(s[0]&lo)-pc(s[1]&hi)-pc(s[2]&onLo)-pc(s[3]&onHi);cost[i]=v;
      if(v<0)return [0,[[i,1]]];
      if(!v&&((s[2]&~forcedLo)||(s[3]&~forcedHi))){pos.push(i);forcedLo|=s[2];forcedHi|=s[3]}
    }
    const roomLo=mask&~(forcedLo|onLo|offLo),roomHi=mask&~(forcedHi|onHi|offHi),need=population+pc(onLo)+pc(onHi)+pc(roomLo)+pc(roomHi)-40;
    if(need<=0)return [1,pos.map(i=>[i,1])];
    const options=[];
    for(let i=0;i<shapes.length;i++){
      let s=shapes[i],x=s[2]&roomLo,y=s[3]&roomHi,available=pc(x)+pc(y);
      if(available>cost[i])options.push([i,x,y,cost[i]]);
    }
    for(let order=0;order<3;order++){
      let uncoveredLo=roomLo,uncoveredHi=roomHi,saved=0,picks=[];
      while(saved<need){
        let best=-1,score=-1,bestGain=0;
        for(let j=0;j<options.length;j++){
          const [,x,y,c]=options[j],sz=pc(uncoveredLo&x)+pc(uncoveredHi&y),gain=sz-c;
          if(gain<=0)continue;
          const s=order===0?gain*64-sz:order===1?gain*1024/(1+c):gain*64+sz;
          if(s>score){score=s;best=j;bestGain=gain}
        }
        if(best<0)break;
        let [key,x,y]=options[best];picks.push(key);uncoveredLo&=~x;uncoveredHi&=~y;saved+=bestGain;
      }
      if(saved>=need)return [1,[...pos,...picks].map(i=>[i,1])];
    }
    const votes=new Float64Array(42);
    for(const [,a,b,c] of options){const scale=(pc(a)+pc(b)-c)/(1+c);for(let x=a;x;x&=x-1)votes[31-Math.clz32(x&-x)]+=scale;for(let x=b;x;x&=x-1)votes[21+31-Math.clz32(x&-x)]+=scale}
    let best=-1;for(let j=0;j<42;j++){if(((j<21?roomLo:roomHi) & 1<<(j%21))&&(best<0||votes[j]>votes[best]))best=j}
    hint.point=best;
    return null;
  };
}
function makeTree(rows) {
  const leaf=makeIntegerCover(rows);
  return function tree(word,population,guard=10){
    function branch(onLo,onHi,offLo,offHi,depth){
      const hint={},cert=leaf(word,population,onLo,onHi,offLo,offHi,hint);
      if(cert)return cert;
      if(depth>=guard||hint.point<0)return null;
      const j=hint.point,x=j<21?1<<j:0,y=j>=21?1<<(j-21):0;
      const yes=branch(onLo|x,onHi|y,offLo,offHi,depth+1);
      if(!yes)return null;
      const no=branch(onLo,onHi,offLo|x,offHi|y,depth+1);
      return no?["s",42+j,yes,no]:null;
    }
    return branch(0,0,0,0,0);
  };
}

function linearCertificate(rows, half, word, population) {
  const selected = new Set();
  const rejected = new Set();
  for (let i = 0; i < half; i++) {
    const set = Math.floor(word / 2 ** i) % 2 ? selected : rejected;
    set.add(i);
  }
  assert.equal(selected.size, population);

  function prove(yes, no) {
    const hint = {};
    let leaf;
    try {
      leaf = dualCertificate(rows, yes, no, population, half, hint);
    } catch (error) {
      if (!["simplex pivot limit", "unexpected unbounded relaxation"].includes(error.message)) throw error;
    }
    if (leaf) {
      const denominator = leaf[1];
      const weights = leaf[0] === "l" ? leaf[2].map(index => [index, 1]) : leaf[2];
      const coefficients = Array(2 * half).fill(0);
      let cost = 0;
      for (const [index, weight] of weights) {
        assert(Number.isSafeInteger(weight) && weight > 0);
        const row = rows[index];
        cost += row.capacity * weight;
        for (const site of row.points) coefficients[site] += weight;
      }
      let deficit = 0;
      let bonus = 0;
      for (let site = 0; site < coefficients.length; site++) {
        if (!no.has(site)) deficit += Math.max(0, denominator - coefficients[site]);
        if (yes.has(site)) bonus += Math.max(0, coefficients[site] - denominator);
      }
      assert(Number.isSafeInteger(cost + deficit + bonus + 41 * denominator));
      assert(cost + deficit < 41 * denominator + bonus);
      return [denominator, weights];
    }
    let point = hint.point;
    if (point === undefined) {
      for (let i = half; i < 2 * half; i++) {
        if (!yes.has(i) && !no.has(i)) { point = i; break; }
      }
    }
    assert(point !== undefined, "no separating free site for " + word);
    return ["s", point, prove(new Set([...yes, point]), no), prove(yes, new Set([...no, point]))];
  }
  return prove(selected, rejected);
}



function checkTree(rows,tree,on,off){
  if(!Array.isArray(tree))throw Error("bad input tree");
  if(tree[0]==='s'){
    const [,i,a,b]=tree;
    assert.ok(Number.isInteger(i)&&42<=i&&i<84&&!on.has(i)&&!off.has(i));
    return checkTree(rows,a,new Set([...on,i]),off)+checkTree(rows,b,on,new Set([...off,i]));
  }
  const [den,weighted]=tree,coeff=Array(84).fill(0);let cost=0;
  assert.ok(Number.isSafeInteger(den)&&den>=0);
  for(const [i,k] of weighted){
    assert.ok(Number.isInteger(i)&&i>=0&&i<rows.length&&Number.isSafeInteger(k)&&k>0);
    cost+=rows[i].capacity*k;
    for(const j of rows[i].points)coeff[j]+=k;
  }
  let surplus=0;
  for(let i=0;i<84;i++){
    if(!off.has(i))cost+=Math.max(0,den-coeff[i]);
    if(on.has(i))surplus+=Math.max(0,coeff[i]-den);
  }
  assert.ok(Number.isSafeInteger(cost+surplus+41*den)&&cost<41*den+surplus);
  return 1;
}


function buildPart(domain,rows,index,size=384){
  if(!Number.isInteger(index)||index<0||index*size>=domain.length)throw Error("invalid range");
  const generate=makeTree(rows),start=index*size,stop=Math.min(domain.length,start+size);
  let leaves=0,largest=0,linear_fallbacks=0;
  const output=[];
  for(let i=start;i<stop;i++){
    const [word,population]=domain[i];if(population!==21)throw Error("wrong population");
    let tree=generate(word,population,10);
    if(!tree){tree=linearCertificate(rows,42,word,population);linear_fallbacks++}
    const on=new Set(),off=new Set();
    for(let j=0;j<42;j++)(Math.floor(word/2**j)%2?on:off).add(j);
    const tips=checkTree(rows,tree,on,off);
    leaves+=tips;largest=Math.max(largest,tips);output.push(JSON.stringify([word,tree]));
  }
  return {text:output.join("\n")+"\n",stats:{index,start,stop,first_word:domain[start][0],
    last_word:domain[stop-1][0],leaves,splits:leaves-(stop-start),largest,linear_fallbacks}};
}

export {buildPart,checkTree};

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const domain=verifyDomain().filter(([,population])=>population===21);
  const index=Number(process.argv[2]);
  const {text,stats}=buildPart(domain,geometricRows(undefined,42),index);
  const stem=String(index).padStart(3,'0');
  writeFileSync(new URL('p21-'+stem+'.jsonl',import.meta.url),text);
  console.log(JSON.stringify({...stats,bytes:Buffer.byteLength(text),sha256:createHash('sha256').update(text).digest('hex')}));
}

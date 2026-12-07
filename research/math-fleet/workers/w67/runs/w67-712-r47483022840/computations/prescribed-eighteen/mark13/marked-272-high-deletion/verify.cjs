'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const {system,grow}=require('./restoration.cjs'),{fastRoots}=require('./bitset.cjs'),{growMarked}=require('./marked-growth.cjs'),{lattice,registry}=require('./physical.cjs');
const read=p=>fs.readFileSync(path.join(__dirname,p)),json=p=>JSON.parse(read(p)),lines=p=>read(p).toString('utf8').trim().split(/\s+/);
const input=zlib.gunzipSync(read('E219-root/complete-root/ordinary219.txt.gz')).toString('ascii').trim().split(/\s+/);
const K14=lattice(14),K15=lattice(15),full14=registry(K14),R=registry(K15),C=registry(K15),U=registry(K15);
function checkWord(reg,K,word,mark,edges,d){
  const v=mark.concat(Array.from({length:K.n},(_,i)=>i).filter(i=>!mark.includes(i)));
  const w=Uint8Array.from(K.points,([a,b,c])=>Number(word[K.index[(1<<v[a])|(1<<v[b])|(1<<v[c])]]));
  assert.equal(w.reduce((s,x)=>s+x),edges);
  let cp=0;for(let i=2;i<K.n;i++)cp+=w[K.index[3|1<<i]];assert.equal(cp,d);
  assert.ok(!w.some((b,i)=>b&&K.other[i].some(q=>q.every(j=>w[j]))));
  return reg.insert(w);
}
const flagged=json('E219-common-basis/basis/flags.json'),ids=json('E219-common-basis/flag-classes.json');
let at=0,rootLinks=0;
for(let i=0;i<input.length;i++){
  const G=system(14,input[i]);
  for(const [a,b]of G.pairs)if(G.codeg[a][b]===10){assert.deepEqual(flagged[at],[i,a,b]);const res=checkWord(full14,K14,input[i],[a,b],219,10);assert.equal(res[1],ids[at++]);}
}
assert.equal(at,876);assert.equal(full14.words.length,615);
const marked=lines('E219-common-basis/complete-marked14.txt');
assert.deepEqual(marked,full14.words.map(w=>Array.from(w).join('')));
let next=0;
for(let part=1;part<=4;part++){
  const dir='E219-root/complete-root/stage-'+part;
  for(const [lo,hi] of json(dir+'/index.json')){
    assert.equal(lo,next);next=hi;
    const core=json(dir+'/part-'+lo+'/parents-'+lo+'-'+hi+'.json');
    assert.equal(core.length,hi-lo);
    for(const [i,na,nb,rows]of core){
      const r=fastRoots(system(14,input[i]),i);
      assert.deepEqual([r.st.nodes,r.st.secondNodes,r.rows],[na,nb,rows]);
      for(const [_,a,x,y,links]of rows)for(const link of links){
        const w=grow(input[i],link,14);checkWord(R,K15,w,[a,14],272,11);rootLinks++;
      }
    }
  }
}
assert.equal(next,34458);assert.equal(rootLinks,663);assert.equal(R.words.length,306);
next=0;let links=0,patterns=0,first=0,second=0;
for(let part=0;part<4;part++){
  const dir='E219-common-part'+part;
  for(const[lo,hi]of json(dir+'/index.json')){
    assert.equal(lo,next);next=hi;
    for(const [i,a,b,words]of json(dir+'/part-'+lo+'/flags-'+lo+'-'+hi+'.json')){
      const p=growMarked(marked[i],true,'ternary'),q=growMarked(marked[i],true,'binary');
      assert.deepEqual(p.st,a);assert.deepEqual(q.st,b);assert.deepEqual(p.ret,words);assert.deepEqual(q.ret,words);
      for(const w of words)checkWord(C,K15,grow(marked[i],w,14),[0,1],272,11);
      links+=words.length;patterns+=a.patterns;first+=a.nodes;second+=b.nodes;
    }
  }
}
assert.equal(next,615);
for(const w of C.words)U.insert(w);
let shared=0;for(const w of R.words)if(!U.insert(w)[0])shared++;
const prior=U.words.length;let high=0;for(const w of lines('E220/marked-272.txt'))if(!U.insert(Uint8Array.from(w,Number))[0])high++;
const physical=lines('marked-E272-full-high.txt'),matched=new Set,highest={};
for(const w of physical){const [added,id]=U.insert(Uint8Array.from(w,Number));assert.ok(!added&&!matched.has(id));matched.add(id);const g=system(15,w),max=272-Math.min(...g.degree);highest[max]=(highest[max]||0)+1;}
assert.equal(matched.size,U.words.length);
const summary={parents:next,patterns,first,second,links,commonTypes:C.words.length,markedRootTypes:R.words.length,overlapRootAndCommon:shared,union219Parents:prior,overlap220:high,unionAll:U.words.length,maximumFourteenDeletion:highest};
assert.deepEqual(summary,json('summary.json'));console.log(JSON.stringify(summary));

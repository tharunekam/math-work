'use strict';
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const {gradeNine}=require('./one-fresh-nine-to-fourteen.cjs');
function pairs(n){const out=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)out.push([i,j]);return out;}
function shape(word,spokes){
  const n=spokes?9:8,E=pairs(n),A=Array.from({length:n},()=>Array(n).fill(-1));let k=0;
  for(const [i,j] of E)A[i][j]=A[j][i]=+(j===8?spokes[i]:word[k++])-1;
  const deletions=n===8?Array.from({length:n},(_,i)=>[i]):E;
  const small=deletions.filter(t=>new Set(E.filter(([i,j])=>!t.includes(i)&&!t.includes(j)).map(([i,j])=>A[i][j])).size<=6);
  return {small,word:n===9&&!small.length?canonicalMetric(E.map(([i,j])=>A[i][j]),9):null};
}
function pentagonTips(){
  const R=require('../verify_eight_seven_chords.js').circleField(5),{one,root,plus,minus,times,shift,constPoly:K}=R;
  const t=shift([one],1),phi=plus([one],plus([root(1)],[root(-1)])),C=plus(K(2),phi),P=times(phi,phi),H=minus(P,t),negative=x=>minus([],x),sq=x=>times(x,x);
  const upper=[[[],K(1)],[H,times(phi,t)],[C,phi],[plus(H,times(C,t)),t]];
  const pins=upper.concat(upper.slice().reverse().map(([x,y])=>[x,negative(y)]));
  const distance=(p,q)=>plus(sq(minus(p[0],q[0])),times(C,sq(minus(p[1],q[1]))));
  const word='1247542136764145753467134121',labels=[];let k=0;
  for(const [i,j] of pairs(8))labels[+word[k++]-1]=distance(pins[i],pins[j]);
  const X=[plus(K(1),times(K(3),phi)),[]],Y=[minus(P,times(times(K(2),phi),t)),[]];
  return [X,Y].map(p=>{const v=pins.map(q=>1+labels.findIndex(d=>!minus(d,distance(p,q)).length));if(v.includes(0))throw Error('unrecognized pentagon tip');return v.join('');});
}
function check(ranked,physical){
  const result=[],remaining=new Set(),tips=pentagonTips();
  for(let i=0;i<10;i++){
    const a=ranked[i],b=physical[i];if(a.i!==40+i||b.i!==a.i||a.words.length!==b.results.length)throw Error('inconsistent input');
    const table=new Map(b.results),rows=[];
    for(const word of a.words){
      const d=shape(word);if(d.small.length){rows.push({word,deleted:d.small[0]});continue;}
      const t=table.get(word);if(!t)throw Error('missing physical word');
      if(['full-cubic-rank','required-cubic-zero'].includes(t.rule)){rows.push({word,rule:t.rule});continue;}
      let profiles;
      if(t.rule==='two-regular-pentagon-pieces'){
        if(word!=='1247542136764145753467134121')throw Error('unknown moving word');profiles=tips;
      }else{
        if(!['cubic-observers','joint-cubic-observers'].includes(t.rule)||t.open!==0||!Array.isArray(t.candidates))throw Error('unprocessed physical obstruction');
        profiles=t.candidates;
      }
      const completions=profiles.map(p=>{const q=shape(word,p);if(q.word)remaining.add(q.word);return q.word?{p,word:q.word}:{p,deleted:q.small[0]};});
      rows.push({word,rule:t.rule,completions});
    }
    result.push({id:a.i,rows});
  }
  return {graphs:result,remaining:[...remaining].map(gradeNine)};
}
module.exports={check,shape,pentagonTips};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const ranked=[],physical=[];
  for(let i=0;i<10;i++){
    ranked.push(read('eleven-seven-eight-ranked-'+i+(i===3?'-complete':'')+'.json'));
    let b;for(const s of ['-final','','-complete']){const f='eleven-seven-eight-physical-'+i+s+'.json';if(fs.existsSync(path.join(__dirname,f))){b=read(f);break;}}
    if(!b)throw Error('missing physical table');physical.push(b);
  }
  console.log(JSON.stringify(check(ranked,physical)));
}

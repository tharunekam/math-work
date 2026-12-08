'use strict';
function boxedGrade(B, stride=10n**22n, options={}){
 const cap=options.cap??15;const edgeHistory=[];
 const S=stride,domain=10000000000n,tolerance=3n;
 const mn=(a,b)=>a<b?a:b,mx=(a,b)=>a>b?a:b,fl=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ce=(a,b)=>-fl(-a,b);
 const cut=(u,v)=>{const a=mx(u[0],v[0]),b=mn(u[1],v[1]);return a>b?null:[a,b];};
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]],twice=a=>[2n*a[0],2n*a[1]],neg=a=>[-a[1],-a[0]];
 function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(v.reduce(mn),S),ce(v.reduce(mx),S)];}
 function sq(a){const x=a[0]*a[0],y=a[1]*a[1];return [a[0]<=0n&&a[1]>=0n?0n:fl(mn(x,y),S),ce(mx(x,y),S)];}
 function div(a,b){if(b[1]<0n)return div(neg(a),neg(b));if(b[0]<=0n)throw Error('zero denominator');
   const p=[a[0],a[1]].flatMap(c=>[b[0],b[1]].map(d=>[fl(c*S,d),ce(c*S,d)]));return [p.map(v=>v[0]).reduce(mn),p.map(v=>v[1]).reduce(mx)];}
 const norm=z=>plus(sq(z[0]),sq(z[1])),diff=(a,b)=>a.map((v,i)=>sub(v,b[i])),distance=(a,b)=>norm(diff(a,b)),zero=[0n,0n];
 const pins=B.xy.map(p=>p.map(s=>[fl((BigInt(s)-tolerance)*S,domain),ce((BigInt(s)+tolerance)*S,domain)]));
 const K=Array(5).fill(null),base=Array(6).fill(0);let e=0;
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){const c=Number(B.hues[e++]),d=distance(pins[i],pins[j]);K[c]=K[c]?cut(K[c],d):d;if(!K[c])throw Error('empty anchor interval');base[c]++;}
 if(K.some(x=>!x||x[0]<=0n))throw Error('bad palette');
 for(let i=0;i<5;i++)for(let j=0;j<i;j++)if(cut(K[i],K[j]))throw Error('undistinguished initial palette');
 const large=K.map(x=>x[0]).reduce(mx),D=[large,9n*K.map(x=>x[1]).reduce(mx)];
 const rows=new Map(),good=[],triples=[];let circumFailures=0;
 function project(pos,given,at,freshMode){
   const vs=pins.map(p=>distance(pos,p)),opts=vs.map((v,l)=>{
     const idx=at.indexOf(l);
     if(idx>=0){const c=given[idx];return cut(v,c===5?D:K[c])?[c]:[];}
     const o=[];for(let c=0;c<5;c++)if(cut(v,K[c]))o.push(c);if(cut(v,D))o.push(5);return o;
   });if(opts.some(a=>!a.length))return;
   function rec(i,word,di){
    if(i===7){const nd=word.split('').filter(c=>c==='5').length;if(freshMode&&nd<3||!freshMode&&nd>2)return;
     const old=rows.get(word);if(old){
      if(!options.firstChartOnly){const px=pos.map((v,j)=>cut(v,old.pos[j])),dc=cut(di,old.di);if(!px.every(Boolean)||!dc){old.empty=true;return;}old.pos=px;old.di=dc;}
     } else {
      rows.set(word,{word,pos,di,empty:false});
      if(options.onFirstChart)options.onFirstChart({word,indices:at.slice(),colors:given.slice(),common:freshMode});
     }return;
    }
    for(const c of opts[i]){const d=c===5?cut(di,vs[i]):di;if(d)rec(i+1,word+c,d);}
   }
   rec(0,'',D);
 }
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)for(let k=j+1;k<7;k++){
   const dirs=[j,k].map(l=>diff(pins[l],pins[i]).map(twice)),[[a,b],[c,h]]=dirs;
   const det=sub(mul(a,h),mul(b,c)),P=sub(norm(pins[j]),norm(pins[i])),Q=sub(norm(pins[k]),norm(pins[i])),idx=[i,j,k];
   if(det[0]<=0n&&det[1]>=0n){
    // det is four times the oriented doubled area. R²=4 * sidesProduct / det².
    const sides=mul(mul(distance(pins[i],pins[j]),distance(pins[i],pins[k])),distance(pins[j],pins[k]));
    if(4n*sides[0]<=mul(sq(det),D)[1])circumFailures++;continue;
   }
   good.push(idx);const put=(du,dv)=>[div(sub(mul(du,h),mul(b,dv)),det),div(sub(mul(a,dv),mul(c,du)),det)];
   project(put(P,Q),[5,5,5],idx,true);
   for(let u=0;u<5;u++)for(let v=0;v<5;v++)for(let w=0;w<5;w++){
     const pos=put(plus(P,sub(K[u],K[v])),plus(Q,sub(K[u],K[w])));
     if(!cut(distance(pos,pins[i]),K[u]))continue;
     project(pos,[u,v,w],idx,false);
   }
 }
 if(circumFailures)throw Error('uncontrolled circumcenter chart');
 for(let m=0;m<128;m++){const v=Array.from({length:7},(_,i)=>i).filter(i=>m>>i&1);if(v.length===5&&!good.some(q=>q.every(i=>v.includes(i))))throw Error('five pins may be collinear');}
 const Z=[...rows.values()].filter(r=>!r.empty),edges=Z.map((z,i)=>Z.slice(0,i).map(w=>distance(z.pos,w.pos)));
 const simple=(v,di)=>{const a=[];for(let i=0;i<5;i++)if(cut(v,K[i]))a.push([i,di]);const d=cut(di,v);if(d)a.push([5,d]);return a;};
 let leaves=0,nodes=0;const full=[];
 function choose(sel,start,di,tally){
  nodes++;if(sel.length===5){if(options.visit)options.visit(B.hues,sel.map(i=>Z[i].word),edgeHistory,tally);leaves++;if(full.length<10)full.push(sel.map(i=>Z[i].word));return;}
  for(let i=start;i<=Z.length-(5-sel.length);i++){const z=Z[i],d=cut(di,z.di);if(!d)continue;
    const n=tally.slice();for(const c of z.word)n[Number(c)]++;if(n.some(v=>v>cap))continue;const incoming=[];
    function joins(j,dd){if(j===sel.length){edgeHistory.push(incoming.slice());choose([...sel,i],i+1,dd,n);edgeHistory.pop();return;}
      for(const [c,d] of simple(edges[i][sel[j]],dd)){n[c]++;if(n[c]<=cap){incoming.push(c);joins(j+1,d);incoming.pop();}n[c]--;}
    }
    joins(0,d);
  }
 }
 choose([],0,D,base);
 return {i:B.i,pat:B.pat,isolatedTriples:good.length,stars:Z.length,nodes,cappedFormalLeaves:leaves,firstLeaves:full};
}
module.exports=boxedGrade;
if(require.main===module){
const fs=require('node:fs'),path=require('node:path');
const input=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-rigid-coordinate-boxes.json'),'utf8'));
if(input.coordinateDenominator!=='10000000000'||input.radiusInCoordinateUnits!==3)throw Error('incorrect box units');
const result=input.models.map(b=>boxedGrade(b));
console.log(JSON.stringify(result,null,2));
}

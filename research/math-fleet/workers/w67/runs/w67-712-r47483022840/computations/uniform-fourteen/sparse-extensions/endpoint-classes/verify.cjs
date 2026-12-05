'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const manifest=JSON.parse(fs.readFileSync(path.join(__dirname,'manifest.json'))),baseline=process.argv[2]||'../orientation-extension-census';
const src=fs.readFileSync(path.join(baseline,'checker/sparse14.cjs'),'utf8');
const sha=b=>crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
assert.equal(sha(Buffer.from(src)),'1efc1a1f2c6c34ab88e42872a876532c43404466');
const core=new Function('require','module',src+'\nreturn {family,shape,choose2,pop,first,audit,auditRoot};')(require,{});
const {family,shape,choose2,pop,first,audit,auditRoot}=core;
const roster=JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(baseline,'checker/order6-10.json.gz'))));

function describe(T,rows){
 const n=T.n,inn=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(rows[i]>>j&1)inn[j]++;
 const basic=T.degree.map((x,i)=>10000*x+100*pop[rows[i]]+inn[i]);
 const lab=basic.map((x,i)=>x+'|'+basic.flatMap((y,j)=>i===j?[]:[y*256+pop[T.links[i][j]]*4+(rows[i]>>j&1)+2*(rows[j]>>i&1)]).sort((a,b)=>a-b).join(','));
 return {T,rows,basic,lab,key:lab.slice().sort().join(';')};
}
function relabel(A,B){
 if(A.key!==B.key)return null;const n=A.T.n,pi=Array(n).fill(-1),fixed=[];
 function go(mask){
   if(mask===A.T.full)return pi.slice();
   let best=0,u=-1;
   for(let i=0;i<n;i++)if(pi[i]<0){
     let opts=0; outer:for(let j=0;j<n;j++){
       if((mask>>j&1)||A.lab[i]!==B.lab[j])continue;
       for(let k=0;k<fixed.length;k++){
         const a=fixed[k],b=pi[a];
         if((A.rows[i]>>a&1)!==(B.rows[j]>>b&1)||(A.rows[a]>>i&1)!==(B.rows[b]>>j&1)||pop[A.T.links[i][a]]!==pop[B.T.links[j][b]])continue outer;
         for(let l=0;l<k;l++){const c=fixed[l];if((A.T.links[i][a]>>c&1)!==(B.T.links[j][b]>>pi[c]&1))continue outer;}
       }
       opts|=1<<j;
     }if(!opts)return null;if(u<0||pop[opts]<pop[best]){best=opts;u=i;}
   }
   fixed.push(u);for(let k=best;k;k&=k-1){let j=first(k);pi[u]=j;const r=go(mask|1<<j);if(r)return r;}pi[u]=-1;fixed.pop();return null;
 }return go(0);
}
function classify(groups){
 const reps=[],ids=new Map(),maps=[];
 for(const {e,id,w}of groups)for(let index=0;index<w.length;index++){
   const row=w[index],A=describe(family(11,row.word),row.rows);
   audit(A.T,A.rows);if(A.T.e!==100)throw Error('wrong ordinary count');
   if(!ids.has(A.key))ids.set(A.key,[]);let dest=-1,perm=null;
   for(const j of ids.get(A.key)){perm=relabel(A,reps[j]);if(perm){dest=j;break;}}
   if(dest<0){dest=reps.length;reps.push(A);ids.get(A.key).push(dest);perm=Array.from({length:11},(_,i)=>i);}
   maps.push({e,id,index,dest,perm});
 }
 return {reps:reps.map(a=>({word:a.T.word,rows:a.rows})),maps};
}
function finalAssessment(row){
 const T=family(11,row.word),rs=row.rows,n=11,full=2047,L=33,ds=rs.map(s=>pop[s]),inc=Array(n).fill(0);
 const missing=165-100-ds.reduce((a,d)=>a+choose2(d),0);
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(rs[a]>>b&1)inc[b]++;
 const hist={ternary:0,shape:0,sizes:0,minDegree:0,clauseHit:0}, allowedShape=new Map();
 // Check distinct ternary assignments by base-3 digits. Form the forced
 // missing pairs explicitly, and test every small subset of extra omissions.
 for(let code=0;code<3**n;code++){
   hist.ternary++;let k=code,I=0,O=0;for(let i=0;i<n;i++){let v=k%3;k=(k-v)/3;if(v===1)I|=1<<i;if(v===2)O|=1<<i;}
   const pattern=I*12+pop[O];if(!allowedShape.has(pattern))allowedShape.set(pattern,shape(12,133,ds.map((x,i)=>x+(I>>i&1)).concat(pop[O]),4));
   if(!allowedShape.get(pattern))continue;hist.shape++;
   const avail=[];
   for(let j=0;j<T.pairs.length;j++){const [a,b]=T.pairs[j];if(((I>>a&1)&&(rs[a]>>b&1))||((I>>b&1)&&(rs[b]>>a&1))||((O>>a&1)&&(O>>b&1)))continue;avail.push(j);}
   const t=avail.length-L;if(t<0||t+missing>6)continue;hist.sizes++;
   const present=T.pairs.map(()=>false),degrees=T.degree.slice();for(const j of avail){present[j]=true;const [a,b]=T.pairs[j];degrees[a]++;degrees[b]++;}
   if(degrees.some(x=>x<L))continue;hist.minDegree++;
   const clauses=T.edges.flatMap(x=>x.pairs.every(j=>present[j])?[x.pairs]:[]);let ok=false;
   function omit(start,k){
      if(!k){if(clauses.every(cl=>cl.some(j=>!present[j])))ok=true;return;}
      for(let i=start;i<=avail.length-k&&!ok;i++){const j=avail[i],[a,b]=T.pairs[j];if(degrees[a]<=L||degrees[b]<=L)continue;
       present[j]=false;degrees[a]--;degrees[b]--;omit(i+1,k-1);degrees[a]++;degrees[b]++;present[j]=true;
      }
   }omit(0,t);if(ok)hist.clauseHit++;
 }
 return hist;
}
const groups=[];for(let i=0;i<manifest.witness_blobs.length;i++){
  const raw=fs.readFileSync(path.join(__dirname,'groups',String(i).padStart(2,'0')+'.json'));assert.equal(sha(raw),manifest.witness_blobs[i]);groups.push(...JSON.parse(raw));
}
assert.deepEqual(groups.map(x=>[x.e,x.id,x.w.length]),manifest.root_groups);
if(process.argv.includes('--regenerate'))for(const g of groups){
 const src=roster['s9e'+g.e][g.id],actual=auditRoot(family(9,src),{through:11,hmin:4,sym:true,limit:100000});assert.deepEqual(g.w,actual.witnesses);
}
const classes=classify(groups),old=JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(__dirname,'classes.json.gz'))));
assert.deepEqual(classes,old);
for(const entry of classes.maps){
 const g=groups.find(x=>x.id===entry.id&&x.e===entry.e),w=g.w[entry.index],R=classes.reps[entry.dest],T=family(11,w.word),C=family(11,R.word),p=entry.perm;
 assert.equal(new Set(p).size,11);for(let i=0;i<11;i++)for(let j=0;j<11;j++){assert.equal(w.rows[i]>>j&1,R.rows[p[i]]>>p[j]&1);for(let k=0;k<11;k++)assert.equal(T.links[i][j]>>k&1,C.links[p[i]][p[j]]>>p[k]&1);}
}
assert.deepEqual(classes.reps.map(finalAssessment),manifest.outcomes);
assert.equal(classes.maps.length,474);assert.equal(classes.reps.length,109);assert(manifest.outcomes.every(x=>x.clauseHit===0));console.log('474 witnesses, 109 actual isomorphism classes, 19309023 ternary assignments, zero links.');

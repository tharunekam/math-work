'use strict';
function dualWithWitness(all,bounds,objective,scale=10000){let nr=bounds.length,n=all.length;const rows=bounds.map((v,i)=>Float64Array.from([...all.map(s=>s.a[i]),...bounds.map((_,j)=>+(i===j)),v]));const obj=Float64Array.from([...all.map(s=>-objective(s)),...bounds.map(()=>0),0]);let last=n+nr;let basis=bounds.map((_,i)=>n+i); for(let it=0;;it++){if(it>3000)throw Error('simplex iterations');let k=-1,mn=-1e-8;for(let c=0;c<last;c++)if(obj[c]<mn){k=c;mn=obj[c];}if(k<0)break;let r=-1,sm=Infinity;
for(let i=0;i<nr;i++)if(rows[i][k]>1e-8){let z=rows[i][last]/rows[i][k];if(z<sm-1e-9){sm=z;r=i;}}if(r<0)throw Error('unbounded');
basis[r]=k;const v=rows[r],d=v[k];for(let j=0;j<=last;j++)v[j]/=d;for(let row of [...rows,obj])if(row!==v){let z=row[k];if(Math.abs(z)>1e-12)for(let j=0;j<=last;j++)row[j]-=z*v[j];}}

let y=Array.from(obj.slice(n,last),q=>Math.max(0,Math.round(q*scale)));for(let s of all){let z=s.a.reduce((a,c,i)=>a+c*y[i],0);if(z<objective(s)*scale)y[0]+=objective(s)*scale-z;}if(y.some(z=>!Number.isSafeInteger(z)))throw Error("invalid dual");const positive=basis.map((z,i)=>[z,rows[i][last]]).filter(x=>x[0]<n&&x[1]>1e-7);return{positive,scale,y,top:y.reduce((a,z,i)=>a+z*bounds[i],0)};}


function make100(LP) {
  const pairs=[], triples=[], tp=[], pidx=Array.from({length:11},()=>[]);
  for(let i=0;i<11;i++)for(let j=i+1;j<11;j++){
    pidx[i][j]=pairs.length;pairs.push((1<<i)|(1<<j));
    for(let k=j+1;k<11;k++)triples.push((1<<i)|(1<<j)|(1<<k));
  }
  for(const t of triples)tp.push(pairs.map((p,j)=>(p&t)===p?j:-1).filter(j=>j>=0));
  const shapes={},subsets={3:[],4:[],5:[],6:[]},allOpts=new Map();
  function list(n,Z,start){
    if(Z.length<n){for(let i=start;i<=11-n+Z.length;i++)list(n,Z.concat(i),i+1);return;}
    const mask=Z.reduce((m,v)=>m|(1<<v),0),ps=pairs.map((p,i)=>(p&mask)===p?i:-1).filter(i=>i>=0);
    const ts=triples.map((t,j)=>(t&mask)===t?j:-1).filter(j=>j>=0);
    const tri=ts.map(k=>ps.reduce((a,p,l)=>tp[k].includes(p)?a|(1<<l):a,0));
    const s={mask,ps,ts,tri,n};shapes[mask]=s;subsets[n].push(s);
  }
  for(const n of [3,4,5,6])list(n,[],0);
  function minimumCover(s,pattern){
    const key=s.n+":"+pattern;
    if(!pattern)return 0;if(allOpts.has(key))return allOpts.get(key);let k=31-Math.clz32(pattern&-pattern);
    let best=99;for(let j=0;j<s.ps.length;j++)if((s.tri[k]>>j)&1){let left=pattern;for(let i=0;i<s.ts.length;i++)if((s.tri[i]>>j)&1)left&=~(1<<i);
      best=Math.min(best,1+minimumCover(s,left));}allOpts.set(key,best);return best;
  }
  function packed(bits,cd,D) {
    const floor=Array.from(cd,x=>Math.max(0,3-x)),start=floor.reduce((a,b)=>a+b,0);
    if(start>D)return [];const needs=[];
    for(const n of [3,4,5,6]){
      for(const s of subsets[n]){let pattern=0;for(let i=0;i<s.ts.length;i++)pattern|=bits[s.ts[i]]<<i;if(n===3&&!pattern)continue;
        const top=s.ps.length-minimumCover(s,pattern);let v=-6*top;
        for(let p of s.ps)v+=9-cd[p]-floor[p];if(v>0)needs.push({s,v});}
      for(let mode=0;mode<4;mode++){const usable=needs.slice();usable.sort((a,b)=> mode===0?b.v-a.v||a.s.ps.length-b.s.ps.length:mode===1?b.v/b.s.ps.length-a.v/a.s.ps.length:mode===2?a.s.ps.length-b.s.ps.length||b.v-a.v:b.v-a.v||b.s.ps.length-a.s.ps.length);
        const used=new Uint8Array(66),w=[];let cost=start;
        for(const t of usable){if(t.s.ps.some(i=>used[i]))continue;for(let p of t.s.ps)used[p]=1;w.push(t.s.mask);cost+=t.v;if(cost>D)return w;}
      }
    }
    const b=4-start,N=55;let candidates=needs.filter(r=>r.v>0);if(!candidates.length)return null;
    const cv=candidates.map(t=>({a:[1,...Array.from({length:N},(_,i)=>+t.s.ps.includes(i))],value:t.v,s:t.s}));let got=LP(cv,[19,...Array(N).fill(1)],x=>x.value);
    const scale=10000,wts=got.positive.map(([i,v])=>[i,Math.max(0,Math.floor(v*scale+1e-7))]).filter(z=>z[1]>0);let mx=0,req=0;const used=Array(N).fill(0);for(let [i,f] of wts){req+=f*cv[i].value;for(let j of cv[i].s.ps){used[j]+=f;mx=Math.max(mx,used[j]);}}if(mx&&req>mx*b)return {den:mx,weights:wts.map(([i,f])=>[cv[i].s.mask,f]),rhs:req};
    return null;
  }
  function value(bits,cd,blocks) {
    let v=cd.reduce((a,x)=>a+Math.max(0,3-x),0);
    for(let mask of blocks){const s=shapes[mask];let pat=0;for(let i=0;i<s.ts.length;i++)pat|=bits[s.ts[i]]<<i;
      v-=6*(s.ps.length-minimumCover(s,pat));for(let p of s.ps)v+=9-cd[p]-Math.max(0,3-cd[p]);}
    return v;
  }
return function(bits){let cd=new Uint8Array(55);for(let i=0;i<165;i++)if(bits[i])for(let p of tp[i])cd[p]++;let w=packed(bits,cd,4);return w;};}
function input(path){const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto'),cp=fs.readFileSync(path);if(crypto.createHash('sha256').update(cp).digest('hex')!=='be3e49af606588d24856ed90975c343d65ac57a4eb0ec3aac9ae7e648ef2f97b')throw Error('wrong joined mask archive');const raw=zlib.gunzipSync(cp);if(crypto.createHash('sha256').update(raw).digest('hex')!=='acdd50c3d11b0fd848348a581af2fdc5e9523e6a6e7a09d94907ef0e68caa38f')throw Error('wrong expanded mask archive');return raw;}

if(require.main===module){const fs=require('node:fs'),raw=input(process.argv[2]),first=Number(process.argv[3]),stop=Number(process.argv[4]),fn=make100(dualWithWitness);if(!Number.isInteger(first)||!Number.isInteger(stop)||first<0||first>=stop||stop>161567)throw Error('invalid range');const rows=[];for(let i=first;i<stop;i++){let bits=Uint8Array.from({length:165},(_,j)=>raw[21*i+(j>>3)]>>(j%8)&1),w=fn(bits);rows.push(!w?null:Array.isArray(w)?{sets:w}:{weights:w.weights,den:w.den});}fs.writeFileSync(process.argv[5],JSON.stringify({schema:'w67-s12-saturated133-max-deletion-100-v1',parent_catalogue:'43214f9e5be2d6c8032983e64cbd689ed91675a0',first,stop,rows})+'\n');}

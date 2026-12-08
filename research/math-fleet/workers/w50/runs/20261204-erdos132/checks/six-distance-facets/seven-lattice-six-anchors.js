'use strict';
function latticeGrade(B){
 const h=BigInt(B.t==='triangular'),V=B.points.map(p=>p.map(BigInt)),old=B.metric.map(BigInt),top=old.at(-1),gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,nk=(a,b)=>a*a+h*a*b+b*b;
 const K=new Set(old.map(s=>s+'/1')),keyFrac=(x,d)=>{const g=gcd(x,d);return (x/g)+'/'+(d/g);};
 function site(a,b,d){if(d<0n){a=-a;b=-b;d=-d;}const g=gcd(gcd(a,b),d);return [a/g,b/g,d/g];}
 const pins=V.map(v=>[...v,1n]),pool=new Map();
 function distance(p,q){const d=p[2]*q[2],x=p[0]*q[2]-q[0]*p[2],y=p[1]*q[2]-q[1]*p[2],n=nk(x,y);return {key:keyFrac(n,d*d),above:n>top*d*d};}
 function candidate(a,b,d){const p=site(a,b,d),pk=p.join(',');if(pool.has(pk))return;let fresh=null;const cols=[];
  for(const z of pins){const w=distance(p,z);cols.push(w.key);if(!K.has(w.key)){if(!w.above||fresh&&w.key!==fresh)return;fresh=w.key;}}
  pool.set(pk,{p,cols,fresh});
 }
 const area=(p,q,r)=>(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]);
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
  if(V.filter(r=>area(V[i],V[j],r)===0n).length>=5)throw Error('five collinear pins');
  for(let k=j+1;k<7;k++){if(!area(V[i],V[j],V[k]))continue;
   const line=(a,b)=>{const x=b[0]-a[0],y=b[1]-a[1];return [2n*x+h*y,h*x+2n*y,nk(...b)-nk(...a)];};
   const [a,b,p]=line(V[i],V[j]),[c,d,q]=line(V[i],V[k]),det=a*d-b*c;
   const put=(x,y)=>candidate(x*d-y*b,a*y-c*x,det);
   put(p,q);for(const r of old)for(const s of old)for(const t of old)put(p+r-s,q+r-t);
  }
 }
 const Z=[...pool.values()],baseCounts=new Map();for(let i=0;i<7;i++)for(let j=0;j<i;j++){const w=distance(pins[i],pins[j]).key;baseCounts.set(w,(baseCounts.get(w)||0)+1);}
 if(baseCounts.size!==5)throw Error('wrong old palette');
 const E=Z.map((v,i)=>Z.slice(0,i).map(w=>distance(v.p,w.p)));let configurations=0,cap=0,minimum=null,largest=7;const profiles={};
 function walk(chosen,start,fresh,counts){
   largest=Math.max(largest,7+chosen.length);
   if(chosen.length===5){configurations++;const freq=[...counts.values()].sort((a,b)=>b-a);
    if(freq.reduce((s,x)=>s+x,0)!==66)throw Error('incorrect frequencies');
    if(freq[0]<=15)cap++;minimum=minimum===null?freq[0]:Math.min(minimum,freq[0]);profiles[freq.join(',')]=(profiles[freq.join(',')]||0)+1;return;
   }
   for(let i=start;i<Z.length;i++){const z=Z[i];if(fresh&&z.fresh&&fresh!==z.fresh)continue;let f=fresh||z.fresh,ok=true;const colors=z.cols.slice();
    for(const j of chosen){const w=E[i][j];if(!K.has(w.key)){if(!w.above||f&&f!==w.key){ok=false;break;}f=w.key;}colors.push(w.key);}
    if(!ok)continue;const c=new Map(counts);for(const k of colors)c.set(k,(c.get(k)||0)+1);walk([...chosen,i],i+1,f,c);
   }
 }
 walk([],0,null,baseCounts);if(cap)throw Error('capped survivor '+B.i);
 return {model:B.i,candidates:Z.length,largestThroughTwelve:largest,orderTwelve:configurations,minimumLargestFrequency:minimum,profiles};
}
const fs=require('node:fs'),path=require('node:path');
const B=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-lattice-six-anchors.json'),'utf8'));
const result=B.models.map(latticeGrade);if(result.length!==167||result.reduce((s,r)=>s+r.orderTwelve,0)!==1407||Math.min(...result.filter(r=>r.orderTwelve).map(r=>r.minimumLargestFrequency))!==18)throw Error('wrong catalogue');
console.log(JSON.stringify(result,null,2));

"use strict";const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const get=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f))),{result,inputs}=require("../finite-replay.cjs");
function poles(input,rows,kbits){const T=2n**BigInt(kbits)-1n,pw=[2n**3328n,13313n**64n,39937n**64n,1238926361552897n**8n,93461639715357977769163558199606896584051237541638188580280321n**2n,2n**104n],out=[];let empty=0,ordinary=0,excluded=0n,total=0n;for(const z of rows){if(!z.forms?.length)continue;let a=4194304n,b=4196191n;for(const q of input[z.index].map(BigInt)){a*=q+1n;b*=q}let A=a,B=b;for(const x of pw){A*=x+1n;B*=x;}const bottom=a/(b-a),den=(B-A)*T-13n*B;if(den<=0n)throw Error('initial denominator');const threshold=T*A/den;for(const s of z.forms){const j=BigInt(s.j),l=BigInt(s.firstK),h=BigInt(s.lastK),off=13313n*j-1n,step=j*39936n;let low=bottom<off?0n:(bottom-off)/step+1n;if(low<l)low=l;const ah=h<low?h:low-1n;if(l<=ah)excluded+=ah-l+1n;if(low>h){empty++;continue}let hi=(threshold<off)?-1n:(threshold-off)/step;if(hi>h)hi=h;if(hi<low){ordinary++;continue;}out.push({index:z.index,j:s.j,first:String(low),last:String(hi),count:String(hi-low+1n)});total+=hi-low+1n;}}return {kbits,empty,ordinary,excluded:String(excluded),nearCount:String(total),near:out}}
function union(rs){const a=rs.map(x=>[BigInt(x.first),BigInt(x.last)]).sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0),b=[];for(const x of a){const y=b.at(-1);if(y&&x[0]<=y[1]+1n){if(x[1]>y[1])y[1]=x[1]}else b.push(x)}return b}
function scanNear(unions,start,end){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),ps=[];
 for(let p=2;p<=8191;p++){let prime=true;for(const v of ps){if(v.p*v.p>p)break;if(p%v.p===0){prime=false;break}}if(!prime)continue;
  const a=39936%p;let root=-1;if(a){let s=a,t=p,u=1,v=0;while(t){const k=Math.floor(s/t);[s,t]=[t,s-k*t];[u,v]=[v,u-k*v]}root=(((-13313*u)%p)+p)%p;if((13313+39936*root)%p!==0)throw Error('sieve root');}else if(13313%p===0)throw Error('constant factor');
  ps.push({p,root});
 }
 const cap=1<<17,bytes=new Uint8Array(cap),result=[];
 for(let i=start;i<end;i++){const [l,h]=unions[i].map(Number);if(!Number.isSafeInteger(l)||!Number.isSafeInteger(h)||l>h||l<8192)throw Error('range');let divisions=0;const hits=[];
  for(let b=l;b<=h;b+=cap){const n=Math.min(cap,h-b+1);bytes.fill(0,0,n);for(const {p,root}of ps){if(root<0)continue;for(let k=(root+p-b%p)%p;k<n;k+=p)bytes[k]=1;}
   const base=13313n+39936n*BigInt(b);for(let k=0;k<n;k++)if(!bytes[k]){const r=base+39936n*BigInt(k);divisions++;if(C%r===0n)hits.push({k:String(b+k),r:String(r)});}
  }
  result.push({i,first:String(l),last:String(h),count:h-l+1,divisions,hits});
 }
 return result;
}
const raw=poles(inputs.map(z=>z.row),result,90);assert.equal(raw.near.length,680);assert.equal(raw.nearCount,"325382081");assert.deepEqual(raw,get("near-90.json"));
const joins=union(raw.near).map(y=>y.map(String));assert.deepEqual(joins,get("unions-90.json"));assert.equal(joins.length,668);
if(require.main===module){const a=Number(process.argv[2]||0),b=Number(process.argv[3]||Math.min(joins.length,a+32)),out=scanNear(joins,a,b);const fp=path.join(__dirname,"scan-"+String(a).padStart(3,"0")+".json");if(fs.existsSync(fp))assert.deepEqual(out,JSON.parse(fs.readFileSync(fp)));console.log(JSON.stringify(out));}
module.exports={raw,joins,scanNear};

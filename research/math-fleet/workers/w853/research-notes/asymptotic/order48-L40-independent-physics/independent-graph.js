'use strict';
function independentGraph(n,L) {
 if(n!==48||L!==40)throw Error('This replay is pinned to n=48,L=40.');
 const R=5; if(!(R*(R+1)<=L&&(R+1)*(R+2)>L))throw Error('displacement radius');
 const last=n-1,full=(1n<<BigInt(last))-1n;
 let states=[{used:0n,e:0,count:1n}],layers=[];
 for(let d=1;d<=last;d++){
  const next=[],which=new Map(),edges=[];
  for(let p=0;p<states.length;p++){const x=states[p];
   for(let j=Math.max(1,d-R);j<=Math.min(last,d+R);j++){
    const bit=1n<<BigInt(j-1);if(x.used&bit)continue;
    const e=x.e+(d-j)**2;if(e>L)continue;const used=x.used|bit;
    const required=Math.max(0,d+1-R-1),due=(1n<<BigInt(required))-1n;if((used&due)!==due)continue;
    if(d===last&&(e!==L||used!==full))continue;
    const key=(used<<6n)|BigInt(e);let k=which.get(key);
    if(k===undefined){k=next.length;which.set(key,k);next.push({used,e,count:0n});}
    next[k].count+=x.count;edges.push(p,k,j);
   }
  }
  layers.push({d,src:states.length,dst:next.length,edges});states=next;
 }
 if(states.length!==1)throw Error('empty final state');const total=states[0].count;
 let viable=new Uint8Array([1]),trimmed=0;for(let a=layers.length-1;a>=0;a--){const l=layers[a],before=new Uint8Array(l.src),keep=[];for(let k=0;k<l.edges.length;k+=3){const u=l.edges[k],v=l.edges[k+1];if(viable[v]){keep.push(u,v,l.edges[k+2]);before[u]=1;}}trimmed+=keep.length/3;l.edges=Int32Array.from(keep);viable=before;}
 if(!viable[0])throw Error('no viable source');
 function maximize(order,energy,fn){if(order!==n||energy!==L)throw Error('scope');const m=fn.length;let v=new Float64Array(m);for(const l of layers){const w=new Float64Array(l.dst*m);w.fill(-Infinity);const cost=[];for(let j=Math.max(1,l.d-R);j<=Math.min(last,l.d+R);j++){const a=fn.map(f=>Number(f(l.d,j)));if(a.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>Number.MAX_SAFE_INTEGER/last))throw Error('unsafe edge');cost[j]=a;}for(let e=0;e<l.edges.length;e+=3){const u=l.edges[e]*m,z=l.edges[e+1]*m,c=cost[l.edges[e+2]];for(let i=0;i<m;i++){const s=v[u+i]+c[i];if(s>w[z+i])w[z+i]=s;}}v=w;}
 if(v.length!==m||Array.from(v).some(x=>!Number.isSafeInteger(x)))throw Error('nonintegral optimum');return {best:Array.from(v,BigInt),stats:{terminals:1}};}
 return {maximize,visit:null,count:total,edges:trimmed,layers:layers.length,states:layers.reduce((v,l)=>v+l.dst,0)};
}
module.exports={independentGraph};

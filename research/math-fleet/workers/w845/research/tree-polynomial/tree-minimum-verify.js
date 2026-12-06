"use strict";
const fs=require('node:fs');
function depthCatalogue(){
 const full=511,cap=32,memo=new Map,wt=Array(512).fill(0);for(let mask=1;mask<=full;mask++){let bit=mask&-mask,w=1+Math.log2(bit);wt[mask]=wt[mask^bit]+(w&-w);}
 function trees(mask,depth){let key=mask+':'+depth;if(memo.has(key))return memo.get(key);let o=[];if(wt[mask]>cap/2**depth)return o;if(!(mask&(mask-1)))o.push(1+Math.log2(mask));else{const pivot=mask&-mask;for(let a=(mask-1)&mask;a;a=(a-1)&mask){let b=mask^a;if(!b||!(a&pivot))continue;
 let xx=trees(a,depth+1);if(!xx.length)continue;let yy=trees(b,depth+1);for(let x of xx)for(let y of yy)o.push([x,y]);}}memo.set(key,o);return o;}return trees(full,0);
}
function mod4NodePlan(t){
 const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r;}return a;},L=[],B=[];function rec(node){if(typeof node==='number')return node;let a=rec(node[0]),b=rec(node[1]),l=a/gcd(a,b)*b;L.push(l);if(l>a)B.push([a,l/a]);if(l>b)B.push([b,l/b]);return 2*l;}const K=rec(t);return{K,L,B};}

function directWitness(t,y){const pl=mod4NodePlan(t),h=y.toString(2).length-1,part=[];
 for(let i=0;i<=h;i++)if((y>>BigInt(i))&1n)part.push(i);
 function prod(skip,mask){let q=new Uint8Array(h+1);q[0]=1;
 for(let i=0;i<pl.B.length;i++){if(i===skip)continue;const[w,l]=pl.B[i],z=new Uint8Array(h+1);for(let d=0;d<=h;d++)z[d]=(q[d]+(d>=w?z[d-w]:0)-(d>=w*l?q[d-w*l]:0))&mask;q=z;}return q;}
 const g=prod(-1,3);let twice=0;for(let s of part){if(g[s]&1)throw Error('selected odd parity degree');twice+=g[s];}if(twice%4!==2)throw Error('invalid dual RHS');
 for(let k=0;k<pl.B.length;k++){let[w,l]=pl.B[k],q=prod(k,1);for(let j=1;j<l&&j*w<=h;j++){let z=0;for(let d of part)if(d>=j*w)z^=q[d-j*w];if(z)throw Error('nonorthogonal column');}}return part.length;}

function verify(data){if(data.period!==10080)throw Error('wrong root weight');const raw=depthCatalogue(),families=new Map;for(let t of raw){const plan=mod4NodePlan(t);if(plan.K!==10080)throw Error('depth enumeration');const f=plan.B.sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(z=>z.join('x')).join('/');if(!families.has(f))families.set(f,t);}const sig=[...families.keys()].sort();if(sig.length!==data.profile_dual_id.length)throw Error('certificate count');let max=0,maximumSupport=0;for(let i=0;i<sig.length;i++){const key=data.dual_hex[data.profile_dual_id[i]];if(!/^[1-9a-f][0-9a-f]*$/.test(key))throw Error('invalid hex');const y=BigInt('0x'+key);const count=directWitness(families.get(sig[i]),y);max=Math.max(max,y.toString(2).length-1);maximumSupport=Math.max(maximumSupport,count);}return{period:data.period,degree:10035,rawTrees:raw.length,distinctFamilies:sig.length,distinctCertificates:new Set(data.profile_dual_id).size,largestCertificateDegree:max,maximumSelectedPositions:maximumSupport,allVerified:true};}
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2]||'tree-minimum-duals.json','utf8')))));
module.exports={verify};

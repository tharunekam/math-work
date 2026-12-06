"use strict";
function profiles(b){const out=[];for(let m=1;m<=8;m++){if(b*m%2)continue;let leaf=Array.from({length:8},(_,i)=>b*(i+1));leaf.splice(m-1,1,b*m/2,b*m/2);leaf.sort((a,b)=>a-b);const used=Array(9).fill(false),lens=Array(9);function dfs(w){if(w===0){out.push({m,lens:lens.slice()});return;}let prev=0;for(let i=0;i<9;i++)if(!used[i]&&leaf[i]!==prev&&leaf[i]%w===0){prev=leaf[i];used[i]=true;lens[w-1]=leaf[i]/w;dfs(w-1);used[i]=false;}}dfs(9);}return out;}
function blockMod4(lens,b,H){
 function bitsProduct(omit){let z=1n;for(let w=1;w<=9;w++)if(w!==omit){let x=0n;for(let k=0;k<lens[w-1];k++)x^=z<<BigInt(w*k);z=x;}return z;}
 const parity8=new Uint8Array(Math.floor(H/b)+1);parity8[0]=1;for(let w=1;w<=8;w++)for(let k=w;k<parity8.length;k++)parity8[k]^=parity8[k-w];let pt=0n;for(let i=0;i<parity8.length;i++)if(parity8[i])pt|=1n<<BigInt(b*i);
 let base=new Uint8Array(H+1);base[0]=1;for(let w=1;w<=9;w++){const q=base.slice();for(let k=1;k<lens[w-1];k++)for(let d=w*k;d<=H;d++)q[d]=(q[d]+base[d-w*k])&3;base=q;}let raw=base.slice();for(let k=1;k<parity8.length;k++)if(parity8[k])for(let d=b*k;d<=H;d++)raw[d]=(raw[d]+base[d-b*k])&3;
 const cols=[];for(let w=1;w<=9;w++){let a=bitsProduct(w),z=0n;for(let k=0;k<parity8.length;k++)if(parity8[k])z^=a<<BigInt(b*k);for(let j=1;j<lens[w-1]&&w*j<=H;j++)cols.push(z<<BigInt(w*j));}
 const pp=bitsProduct(-1);for(let k=1;k<parity8.length;k++)if(parity8[k])cols.push(pp<<BigInt(b*k));
 const piv=new Map;let rank=0;for(let n=0;n<=H;n++){if(raw[n]&1)continue;let eq=BigInt(raw[n]>>1),d=1n<<BigInt(n);for(let i=0;i<cols.length;i++)if(cols[i]&d)eq|=1n<<BigInt(i+1);
 while(eq>1n){let v=eq&~1n,p=v&-v,q=piv.get(p);if(q===undefined){piv.set(p,eq);rank++;eq=0n;break;}eq^=q;}if(eq===1n)return{bad:n,rank,variables:cols.length};}return{bad:null,rank,variables:cols.length,piv,parity8};}
function exactMod8Family(lens,b,H,limitDim=24){
 const g=blockMod4(lens,b,H);if(g.bad!==null)return{mod4:g.bad};
 const vars=g.variables,free=[],piv=Array.from({length:vars},(_,i)=>g.piv.get(1n<<BigInt(i+1)));for(let i=0;i<vars;i++)if(piv[i]===undefined)free.push(i);
 if(free.length>limitDim)return{dim:free.length,limited:true};
 function weightedBits(a){let z=0;while(a){let c=Number(a&0xffffffffn)>>>0;c^=c>>>16;c^=c>>>8;c^=c>>>4;z^=0x6996>>>(c&15)&1;a>>=32n;}return z;}
 function solve(v,inhom){let a=v;for(let i=vars-1;i>=0;i--)if(piv[i]!==undefined){let r=piv[i],s=weightedBits(r&a)^(inhom?Number(r&1n):0);if(s)a|=1n<<BigInt(i+1);}return a;}
 const origin=solve(0n,true),directions=free.map(i=>solve(1n<<BigInt(i+1),false));
 function evaluate(bits,integer=false){let ix=0,sg=()=>bits>>BigInt(++ix)&1n?-1:1,a=new Int32Array(H+1);a[0]=1;const blocks=[];for(let w=1;w<=9;w++){let q=a.slice(),word=[];for(let k=1;k<lens[w-1]&&k*w<=H;k++){const v=sg();word.push(v);for(let n=w*k;n<=H;n++)q[n]+=v*a[n-w*k];}blocks.push(word);a=q;}let q=a.slice(),tail=[1];for(let k=1;k<g.parity8.length;k++){let v=g.parity8[k]?sg():0;tail.push(v);if(v)for(let n=b*k;n<=H;n++)q[n]+=v*a[n-b*k];}if(ix!==vars)throw Error("wrong variable count");if(integer)return {coeffs:Array.from(q),blocks,tail};let fail=0n;
 for(let n=0;n<=H;n++){let v=q[n]&7;if((v&1)===0&&(v&3)!==0)throw Error("not mod 4 flat");if(v!==0&&v!==1&&v!==7)fail|=1n<<BigInt(n);}return fail;}
 const dim=free.length,zero=evaluate(origin),lin=directions.map(v=>evaluate(origin^v)^zero),quad=Array.from({length:dim},()=>Array(dim).fill(0n));for(let i=0;i<dim;i++)for(let j=0;j<i;j++){let c=evaluate(origin^directions[i]^directions[j])^lin[i]^lin[j]^zero;quad[i][j]=quad[j][i]=c;}
 let survivors=0,found=null,firstmask=null;const delta=lin.slice();let bad=zero,word=origin;for(let k=0;k<2**dim;k++){
 if(k){const flip=31-Math.clz32(k&-k);word^=directions[flip];bad^=delta[flip];for(let i=0;i<dim;i++)delta[i]^=quad[i][flip];}
 if(k<35||k===(2**dim>>1)||k===2**dim-1){let direct=evaluate(word);if(direct!==bad)throw Error("quadratic reconstruction");}
 if(!bad){survivors++;const z=evaluate(word,true);if(firstmask===null)firstmask=k;if(z.coeffs.every(v=>Math.abs(v)<=1)){found=z;break;}}}
 return{dim,checked:2**dim,mod8:survivors,firstmask,win:found};}
const p=profiles(6),receipt=[];for(let i=0;i<p.length;i++){const q=blockMod4(p[i].lens,6,169);if(q.bad===null)throw Error("missing contradiction at 169");const t=q.bad<=137?null:exactMod8Family(p[i].lens,6,137);if(t&&(t.win||t.mod8||t.limited))throw Error("survivor");receipt.push([i,p[i].m,p[i].lens,q.bad,t?t.dim:null,t?t.checked:0]);}console.log(JSON.stringify({count:p.length,total:receipt.reduce((a,r)=>a+r[5],0),profiles:receipt}));

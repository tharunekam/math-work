
function generalizedProfiles(K=10080){const options=Array.from({length:9},(_,i)=>{let r=[];for(let g=2;K%(g*(i+1))===0;g*=2)r.push(K/g);return r;});const lens=[],out=[];function go(w,remain){if(w===9){if(!remain)out.push(lens.slice());return;}for(let L of options[w]){if(L>remain)continue;lens.push(L/(w+1));go(w+1,remain-L);lens.pop();}}go(0,K);return out;}
function modularKernelBase(lens,H,omit=-1,mod=4){let a=new Uint8Array(H+1);a[0]=1;for(let w=1;w<=9;w++)if(omit!==w-1){let b=new Uint8Array(H+1),l=lens[w-1];for(let d=0;d<=H;d++)b[d]=(a[d]+(d>=w?b[d-w]:0)-(d>=w*l?a[d-w*l]:0)+mod)&(mod-1);a=b;}return a;}

function profileSweep(lens,opt={}){
 const K=lens.reduce((s,l,i)=>s+(i+1)*l,0),H=K-45,B=modularKernelBase(lens,H),co=lens.map((_,i)=>modularKernelBase(lens,H,i,2)),state=lens.map((_,i)=>Array(i+1).fill(0n)),mask=lens.map(l=>(1n<<BigInt(l-1))-1n),offs=[];let off=0n;for(let l of lens){offs.push(off);off+=BigInt(l-1);}const pool=new Map(),track=!!opt.dual;let xor=0;
 for(let d=1;d<=H;d++){let a=0n,bit=(B[d]>>1)&1,cert=track?1n<<BigInt(d):0n;for(let i=0;i<9;i++){const w=i+1,n=d%w;let v=(state[i][n]<<1n)&mask[i];if(d>=w)v|=BigInt(co[i][d-w]);state[i][n]=v;if(!(B[d]&1))a|=v<<offs[i];}
 if(B[d]&1)continue;while(a){const key=a&-a,z=pool.get(key);if(!z){pool.set(key,[a,bit,cert]);break;}a^=z[0];bit^=z[1];if(track)cert^=z[2];xor++;}
 if(a===0n&&bit){return{ok:false,degree:d,rank:pool.size,xor,mask:track?cert.toString(16):null};}}
 return{ok:true,degree:H,rank:pool.size,xor};
}
const masks=[],profiles=[];for(const lens of generalizedProfiles()){const r=profileSweep(lens,{dual:true});if(r.ok)throw Error("feasible profile");let id=masks.indexOf(r.mask);if(id<0){id=masks.length;masks.push(r.mask);}profiles.push([lens,id]);}console.log(JSON.stringify({K:10080,weights:[1,2,3,4,5,6,7,8,9],mask_format:"bit n is the coefficient functional at degree n",masks,profiles}));

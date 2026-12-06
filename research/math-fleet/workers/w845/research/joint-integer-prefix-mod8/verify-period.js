"use strict";
function seamColumns2(r,c){const L=96,K=Array.from({length:9},(_,j)=>{let f=new Uint8Array(L);f[0]=1;let w=j+1;for(let d=w;d<L;d+=w)f[d]=r.rows[j][d/w-1]==="+"?1:3;return f;});
 function inv(f){let v=new Uint8Array(L);v[0]=1;for(let d=1;d<L;d++){let z=0;for(let k=1;k<=d;k++)z+=f[k]*v[d-k];v[d]=(-z)&3;}return v;}
 let ta=Array(96).fill(0);ta[0]=1;let cols=K.map(inv);for(let f of cols){let v=[];for(let d=0;d<L;d++){let k=0;for(let i=0;i<=d;i++)k+=f[i]*ta[d-i];v.push(k&3);}ta=v;}cols.push(ta);
 let p=new Uint8Array(10080);p[0]=1;for(let w=1;w<=9;w++)for(let i=w;i<10080;i++)p[i]^=p[i-w];
 function present(d,j){return j===9?p[d%10080]!==0:d%(j+1)===0;}
 let reserved=new Set,derived=[];for(let terms of c.g){let first=Math.min(...terms.map(([id])=>Math.floor(id/10))),v=new Uint8Array(c.end-first);for(let [id,sg]of terms){let d=Math.floor(id/10),j=id%10;if(reserved.has(id)||!present(d,j)||sg!==1&&sg!==-1||d>=c.b||d<first)throw Error("invalid reserved generator");reserved.add(id);for(let i=d;i<c.end;i++)v[i-first]=(v[i-first]+sg*cols[j][i-d])&3;}
 if(v.slice(0,c.b-first).some(x=>x))throw Error("premature residue");derived.push(v.slice(c.b-first));}return{cols,p,present,reserved,derived};}
function missingColumns(L,cols,two=-1){
 const levels=Array.from({length:L},()=>[]);for(const c of cols){const j=c.findIndex((v,k)=>v%(k===two?2:4)!==0);if(j>=0)levels[j].push(c);}
 let level=[2*L,2*L],left=[0,1],right=[0,1],intern=Array.from({length:2*L},()=>new Map),peak=2;
 const varAt=(k,v,t)=>level[v]===k?(t?right[v]:left[v]):v;
 function branch(k,l,r){if(l===r)return l;let key=l+":"+r,v=intern[k].get(key);if(v!==undefined)return v;v=level.length;level.push(k);left.push(l);right.push(r);intern[k].set(key,v);return v;}
 function refresh(v){const ol=level,oa=left,ob=right;level=[2*L,2*L];left=[0,1];right=[0,1];intern=Array.from({length:2*L},()=>new Map);let map=new Map;
 function save(x){if(x<2)return x;if(map.has(x))return map.get(x);let y=branch(ol[x],save(oa[x]),save(ob[x]));map.set(x,y);return y;}return save(v);}
 let root=0;for(let s=L-1;s>=0;s--){
 // A vector can initially use the suffix only if its new first coordinate is zero.
 root=branch(2*s,s===two?root:branch(2*s+1,root,1),1);
 for(const col of levels[s]){
  let shifted=new Map,meet=new Map;
  function translate(v){if(v<2)return v;if(shifted.has(v))return shifted.get(v);
    let i=Math.floor(level[v]/2),k=2*i,b=col[i],ch=[];
    for(let r=0;r<4;r++){let z=(r-b)&3;ch[r]=translate(varAt(k+1,varAt(k,v,z&1),z>>1));}
    let y=branch(k,branch(k+1,ch[0],ch[2]),branch(k+1,ch[1],ch[3]));shifted.set(v,y);return y;
  }
  function and(v,w){if(!v||!w)return 0;if(v===1||v===w)return w;if(w===1)return v;if(v>w){let z=v;v=w;w=z;}let key=v+":"+w,z=meet.get(key);if(z!==undefined)return z;
   let k=Math.min(level[v],level[w]);z=branch(k,and(varAt(k,v,0),varAt(k,w,0)),and(varAt(k,v,1),varAt(k,w,1)));meet.set(key,z);return z;}
  root=and(root,translate(root));peak=Math.max(peak,level.length);
  if(level.length>7000)root=refresh(root);if(root===0)break;
 }
 }
 return {empty:root===0,peak};
}
function verify(seed,c){
 if(c.end!==10080||c.b!==10032||c.seed_through!==20159||c.g.length!==3)throw Error("seam shape");
 let ex=Array(137).fill(0n);ex[0]=1n;for(let w=1;w<=9;w++){let old=ex;ex=old.slice();for(let j=1;j<=Math.floor(136/w);j++){let sign=seed.rows[w-1][j-1];if(sign!=="+"&&sign!=="-")throw Error("invalid seed sign");for(let d=j*w;d<=136;d++)ex[d]+=(sign==="+"?1n:-1n)*old[d-j*w];}}if(ex.some((u,d)=>u!==BigInt(seed.coefficients[d])||u < -1n||u>1n))throw Error("integer certificate");
 const S=seamColumns2(seed,c),L=c.end-c.b;
 let D=1n,P=0n;for(let w=1;w<=9;w++)D^=D<<BigInt(w);for(let n=10079;n>=0;n--)P=(P<<1n)|BigInt(S.p[n]);let pd=0n;for(let j=0;j<=45;j++)if(D>>BigInt(j)&1n)pd^=P<<BigInt(j);if(pd!==(1n|(1n<<10080n)))throw Error("wrong masks");
 function plain(a,l){let arr=[];for(let k=0;k<l;k++)for(let j=0;j<10;j++)if(S.present(a+k,j)&&!S.reserved.has(10*(a+k)+j))arr.push(Uint8Array.from({length:l},(_,ix)=>ix<k?0:S.cols[j][ix-k]));return arr;}
 let end=0,peak=0,short=0,n=0;for(let[a,l]of c.blocks){if(a!==end||!Number.isInteger(l)||l<1||l>96||a+l>c.b)throw Error("block sequence");let z=missingColumns(l,plain(a,l));if(!z.empty)throw Error("gap in ordinary coverage at "+a);peak=Math.max(peak,z.peak);end+=l;n++;if(l<=7)short++;}
 if(end!==c.b)throw Error("ordinary endpoint");
 let [v,w,h]=S.derived,spots=[16,24,40,46];if(h.some((x,k)=>x!==(spots.includes(k)?2:0)))throw Error("even generator identity");let arr=plain(c.b,L).concat([v,w]);
 // The shear subtracts coordinate 16 from the three later indicated coordinates.
 // It sends the third distinguished generator to twice the sixteenth unit vector.
 for(let a of arr){for(let k of spots.slice(1))a[k]=(a[k]-a[16])&3;a[16]&=1;}
 let z=missingColumns(L,arr,16);if(!z.empty)throw Error("seam has a missing residue class");
 return {integer_flat_seed_through:136,finite_modular_prefix_kept_through:c.seed_through,period:10080,ordinary_blocks:n,signed_groups:3,preassigned_source_slots:S.reserved.size,seam_length:L,ordinary_peak_binary_nodes:peak,seam_peak_binary_nodes:z.peak,conclusion:"all positive degrees have product residue 0, 1, or 7 modulo 8"};}
if(require.main===module){const fs=require("fs");console.log(JSON.stringify(verify(...process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,"utf8")))),null,2));}
module.exports={verify};

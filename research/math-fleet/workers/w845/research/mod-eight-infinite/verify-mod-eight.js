"use strict";

function data(seed){
 const period=10080,h=124,p=Array(period).fill(0);p[0]=1;let D=1n;
 for(let w=1;w<=9;w++){D^=D<<BigInt(w);for(let n=w;n<period;n++)p[n]^=p[n-w];}
 let P=0n;for(let n=period-1;n>=0;n--)P=2n*P+BigInt(p[n]);
 let prod=0n;for(let j=0n;j<=45n;j++)if(D>>j&1n)prod^=P<<j;if(prod!==(1n|(1n<<10080n)))throw Error("parity period");
 let exact=[1n,...Array(h).fill(0n)];for(let w=1;w<=9;w++){const row=seed.rows[w-1];if(row.length!==Math.floor(h/w)||/[^+-]/.test(row))throw Error("input row");let t=exact.slice();for(let i=1;i<=row.length;i++)for(let k=w*i;k<=h;k++)t[k]+=(row[i-1]==="+"?1n:-1n)*exact[k-w*i];exact=t;}
 if(seed.C.length!==125||exact.some((v,n)=>![-1,0,1].includes(seed.C[n])||(v-BigInt(seed.C[n]))%8n!==0n))throw Error("seed");
 // Normalize the column matrix by the reciprocal of the seed product.
 const L=48,inv=ar=>{let q=Array(L).fill(0);q[0]=1;for(let n=1;n<L;n++){let v=0;for(let i=1;i<=n;i++)v-=ar[i]*q[n-i];q[n]=v&3;}return q;};
 const cols=seed.rows.map((row,i)=>{let a=Array(L).fill(0);a[0]=1;for(let j=1;j*(i+1)<L;j++)a[j*(i+1)]=row[j-1]==="+"?1:-1;return inv(a);});
 cols.push(inv(exact.slice(0,L).map(x=>Number(x&3n))));
 return {p,cols,firstIntegerFailure:exact.findIndex(v=>v< -1n||v>1n)};
}

// A reduced binary diagram denotes M, the set of still missing residue vectors.
// Two Boolean levels per coordinate read the low bit and then the high bit.
function missing(a,L,I){
 let level=[2*L,2*L],left=[0,1],right=[0,1],intern=Array.from({length:2*L},()=>new Map),peak=2;
 const varAt=(k,v,t)=>level[v]===k?(t?right[v]:left[v]):v;
 function branch(k,l,r){if(l===r)return l;let key=l+":"+r,v=intern[k].get(key);if(v!==undefined)return v;v=level.length;level.push(k);left.push(l);right.push(r);intern[k].set(key,v);return v;}
 function refresh(v){const ol=level,oa=left,ob=right;level=[2*L,2*L];left=[0,1];right=[0,1];intern=Array.from({length:2*L},()=>new Map);let map=new Map;
 function save(x){if(x<2)return x;if(map.has(x))return map.get(x);let y=branch(ol[x],save(oa[x]),save(ob[x]));map.set(x,y);return y;}return save(v);}
 let root=0;for(let s=L-1;s>=0;s--){
 // A vector can initially use the suffix only if its new first coordinate is zero.
 root=branch(2*s,branch(2*s+1,root,1),1);
 for(let j=0;j<10;j++){const n=a+s;if(I.omit&&I.omit.has(n*10+j))continue;if(j<9?n%(j+1)!==0:!I.p[n%10080])continue;
  let shifted=new Map,meet=new Map;
  function translate(v){if(v<2)return v;if(shifted.has(v))return shifted.get(v);
    let i=Math.floor(level[v]/2),k=2*i,b=I.cols[j][i-s],ch=[];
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
function direct(a,L,I){
 const size=4**L,m=(size-1)&0x55555555,seen=new Uint8Array(size),elems=new Uint32Array(size);let k=1;seen[0]=1;
 for(let d=0;d<L;d++)for(let j=0;j<10;j++)if(j===9?I.p[(a+d)%10080]:(a+d)%(j+1)===0){let v=0;for(let x=d;x<L;x++)v+=4**x*I.cols[j][x-d];let prev=k;for(let z=0;z<prev;z++){const t=elems[z],y=(t^v)^((t&v&m)<<1);if(!seen[y]){seen[y]=1;elems[k++]=y;}}}return k===size;
}
function verify(seed,cert){
 const I=data(seed);let next=125,peak=0,short=0,cal=0;
 for(const [a,l] of cert.path){if(a!==next||!Number.isInteger(l)||l<1||l>48||a+l-1>=2*a)throw Error("invalid block boundary");let z=missing(a,l,I);if(!z.empty)throw Error("uncovered block "+a);peak=Math.max(peak,z.peak);next+=l;if(l<=8){if(!direct(a,l,I))throw Error("direct check");short++;}}
 if(next!==10205)throw Error("period endpoint");for(let a=119;a<=145;a++)for(let l=1;l<=7;l++){if(missing(a,l,I).empty!==direct(a,l,I))throw Error("direct calibration");cal++;}
 return {period:10080,phase_start:125,end_exclusive:next,blocks:cert.path.length,max_length:Math.max(...cert.path.map(v=>v[1])),first_nonternary_integer_seed_coefficient:I.firstIntegerFailure,covered_by_complement:true,direct_short_blocks:short,direct_calibrations:cal,peak_binary_nodes:peak};
}
if(require.main===module){const fs=require("fs");console.log(JSON.stringify(verify(...process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,"utf8")))),null,2));}
module.exports={verify,data,missing,direct};
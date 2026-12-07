import {readFileSync,writeFileSync} from 'node:fs';
const d=JSON.parse(readFileSync('binary-masses.json'));
const L55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
if(L55.length!==1980)throw Error('quinary phase input');
const S=1n<<60n;
function insist(v,m){if(!v)throw Error(m);}
function fibonacci(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
function primary(p,q,k){
 const f=fibonacci(p,12*2*q+12),out=Array.from({length:p},()=>new Map),labels=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k){
  for(let a=0;a<2;a++)for(let b=0;b<2;b++){const l=labels.length;labels.push([h,g,a,b]);const m=new Map;
   for(let i=a;i<2*q;i+=2)for(let j=b;j<2*q;j+=2){const r=(f[2*h+12*i]+f[2*g+12*j]**2)%p,bit=1<<((i%q)*q+j%q);m.set(r,(m.get(r)??0)|bit);}
   for(const [r,x] of m)out[r].set(l,x);
  }}
 return {out,labels};
}

const results=[];
for(let k=0;k<2;k++){
 const raw=readFileSync('terminal-pair-'+k+'.tsv','utf8').trim(),ts=raw?raw.split('\n').map(s=>s.split(' ')):[];
 const table=primary(41,5,k),A=table.out,B=primary(2521,5,k).out,pr=[3,7,23],fs=pr.map(p=>fibonacci(p,61)),cols=[5,11].map(p=>fibonacci(p,61));
 const group=new Map;for(const r of ts){if(!group.has(r[0]))group.set(r[0],new Set);group.get(r[0]).add(+r[2]);}
 const coarse=table.labels.map(([h,g,a,b])=>{const vals=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)vals.push(pr.map((p,l)=>(fs[l][2*h+12*i]+fs[l][2*g+12*j]**2)%p));return Array.from({length:483},(_,s)=>vals.filter(x=>x[0]!==s%3&&x[1]!==Math.floor(s/3)%7&&x[2]!==Math.floor(s/21)).length);});
 const allowed=table.labels.map(([h,g])=>Array.from({length:55},(_,w)=>{let z=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,v)=>(cols[v][2*h+12*i]+cols[v][2*g+12*j]**2)%p!==w%p))z|=1<<(i*5+j);return z;}));
 const pending=new Map;let total=0,pass=0,minimum=S;
 for(let r=0;r<A.length;r++)for(let s=0;s<B.length;s++){
  const masks=table.labels.map((_,j)=>(A[r].get(j)??0)|(B[s].get(j)??0));
  let bad=0n;for(let j=0;j<64;j++)if(pc(masks[j])>=4)bad|=1n<<BigInt(j);
  const sigs=group.get(String(bad));if(!sigs)continue;
  for(let w=0;w<55;w++){const flags=table.labels.map(([h,g],j)=>L55[(6*h+g)*55+w]-pc(masks[j]&allowed[j][w])<3);
   let mask=0n;for(let z=0;z<64;z++)if(flags[z])mask|=1n<<BigInt(z);
   for(const v of sigs){let used=0,m=0;for(let z=0;z<64;z++)if(flags[z])used+=coarse[z][v];else if(coarse[z][v])m++;
    const target=Math.max(32,m),beta=BigInt(d.survival[k])+BigInt(d.prefix[k][v]-1112)*S/4096n,gap=beta-BigInt(used)*S/256n-BigInt(target)*S/1024n;
    total++;if(gap<minimum)minimum=gap;if(gap>0n){pass++;continue;}
    const ky=[String(mask),v,used,target].join(',');pending.set(ky,(pending.get(ky)??0)+1);
   }
  }
 }
 const expected=ts.reduce((n,r)=>n+Number(r[3]),0)*55;insist(total===expected,'coverage');
 const lines=[...pending].map(([key,w])=>{const [mask,sig,n,t]=key.split(',');return [mask,mask,sig,w,n,(k?28437:28434)+256*Number(t)].join(' ');});
 writeFileSync('terminal-refined-'+k+'.tsv',lines.join('\n')+(lines.length?'\n':''));
 results.push({parity:k,weighted_with_mod55:total,passed_coarse:pass,remaining_weight:total-pass,remaining_unique:pending.size,minimum_refined_gap:String(minimum)});
}
console.log(JSON.stringify(results));
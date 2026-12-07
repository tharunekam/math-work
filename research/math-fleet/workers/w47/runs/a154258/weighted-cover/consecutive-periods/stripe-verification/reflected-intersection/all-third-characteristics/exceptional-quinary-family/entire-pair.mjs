import {readFileSync,writeFileSync} from 'node:fs';
const d=JSON.parse(readFileSync(process.argv[2]));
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
const stats=[];
for(let k=0;k<2;k++){
 const table=primary(41,5,k),A=table.out,B=primary(2521,5,k).out,pr=[3,7,23],fs=pr.map(p=>fibonacci(p,61));
 const bins=new Map;for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
  let bad=0n;for(const [label,x] of A[i])if(pc(x|(B[j].get(label)??0))>=4)bad|=1n<<BigInt(label);
  bins.set(bad,(bins.get(bad)??0)+1);
 }
 const cells=table.labels.map(([h,g,a,b])=>{const vals=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)vals.push(pr.map((p,l)=>(fs[l][2*h+12*i]+fs[l][2*g+12*j]**2)%p));return Array.from({length:483},(_,s)=>vals.filter(x=>x[0]!==s%3&&x[1]!==Math.floor(s/3)%7&&x[2]!==Math.floor(s/21)).length);});
 let total=0,pass=0,fail=[],minimum=S;
 for(const [bad,w] of bins)for(let j=0;j<483;j++){
  let used=0,m=0;for(let i=0;i<64;i++)if(bad>>BigInt(i)&1n)used+=cells[i][j];else if(cells[i][j])m++;
  const beta=BigInt(d.survival[k])+BigInt(d.prefix[k][j]-1112)*S/4096n;
  const target=Math.max(32,m); // target/1024 is max(1/32,m/1024).
  const gap=beta-BigInt(used)*S/256n-BigInt(target)*S/1024n;
  if(gap<minimum)minimum=gap; total+=w;if(gap>0n){pass+=w;continue;}
  fail.push([String(bad),String(bad),j,w,used,(k?28437:28434)+256*target]);
 }
 insist(total===41*2521*483,'total');
 writeFileSync('terminal-pair-'+k+'.tsv',fail.map(r=>r.join(' ')).join('\n')+(fail.length?'\n':''));
 stats.push({parity:k,distinct_label_sets:bins.size,total_assignments:total,coarse_pass:pass,terminal_pairs:fail.length,minimum_coarse_gap:String(minimum)});
}
console.log(JSON.stringify(stats));

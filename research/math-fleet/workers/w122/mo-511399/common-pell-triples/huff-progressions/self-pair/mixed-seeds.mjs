import assert from 'node:assert/strict';
import fs from 'node:fs';
const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
export function mixedSeeds(R){const max=R*R+1,ps=[];for(let p=2;p<=R+1;p++){let ok=true;for(const q of ps){if(q*q>p)break;if(p%q===0){ok=false;break;}}if(ok)ps.push(p);}
 const rows=new Map,stats={R,split:0,terminal:0,visits:[0,0],marks:0,models:0,hist:{},rich:[]};
 function save(A,B,C,y,kind){if(A<=1n||B<=1n||A===B)return;if(A>B)[A,B]=[B,A];assert(A+B-1n===C&&A*B*C===y*y);
 const x=gcd(A-1n,B-1n),a=(A-1n)/x,b=(B-1n)/x,idx=a+','+b,entry=[String(x),String(y)];
 let z=rows.get(idx);if(!z){z=[];rows.set(idx,z);}if(!z.some(p=>p[0]===entry[0])){z.push(entry);stats.marks++;}stats[kind]++;
 }
 function factor(n){const v=[];for(const p of ps){if(p*p>n)break;let j=0;while(n%p===0){n/=p;j++;}if(j)v.push([p,j]);}if(n>1)v.push([n,1]);return v;}
 for(let r=2;r<=R;r++){const A=BigInt(r*r),D=r*r-1,fsD=factor(D),sf=[1];for(const [p]of fsD){const m=sf.length;for(let i=0;i<m;i++)sf.push(sf[i]*p);}
 for(const e of sf){const L=D/e,ds=[1];for(const[p,j]of fsD){const m=ds.length;let v=1;for(let k=1;k<=j-(e%p===0?1:0);k++){v*=p;for(let i=0;i<m;i++){const d=ds[i]*v;if(d*d<L)ds.push(d);}}}
 for(const u of ds){stats.visits[0]++;const h=L/u;if(u>=h||(h+u)%2)continue;const v=BigInt((h-u)/2),w=BigInt((h+u)/2),z=BigInt(e);save(A,z*v*v,z*w*w,BigInt(r)*z*v*w,'split');}}
 const U=r*r+1,es=[1];for(const[p]of factor(U)){const l=es.length;for(let i=0;i<l;i++)es.push(es[i]*p);}
 for(const e of es){const L=U/e,lim=Math.floor(Math.sqrt(L/2));for(let u=1;u<=lim;u++){stats.visits[1]++;const v=Math.floor(Math.sqrt(L-u*u));if(u>=v||u*u+v*v!==L)continue;save(BigInt(e*u*u),BigInt(e*v*v),A,BigInt(e)*BigInt(r)*BigInt(u*v),'terminal');}}
 }
 stats.models=rows.size;for(const[k,marks]of rows){stats.hist[marks.length]=(stats.hist[marks.length]||0)+1;if(marks.length>=2){const ab=k.split(',').map(BigInt);stats.rich.push({abc:[...ab,ab[0]+ab[1]].map(String),marks});}}
 return{stats,rows};}
if(process.argv[2]){const R=Number(process.argv[2]),{stats,rows}=mixedSeeds(R);fs.writeFileSync('mixed-seeds-'+R+'.json',JSON.stringify(stats)+'\n');if(process.argv[3]){const out=fs.createWriteStream(process.argv[3]);for(const[k,marks]of rows)out.write(k.replace(',',' ')+' '+marks.map(p=>p.join(':')).join(' ')+'\n');out.end();}console.log(JSON.stringify({...stats,rich:stats.rich.filter(r=>r.marks.length>=3).slice(0,15)}));}

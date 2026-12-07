import {readFileSync} from 'node:fs';
const x=JSON.parse(readFileSync('ter/coupled-ternary-towers.json','utf8')).joint, Q=81,sites=Q*Q,ps=x.primes.map(BigInt);
function fib(p,n){const a=[0n,1n];while(a.length<n)a.push((a.at(-1)+a.at(-2))%p);return a;}
function phase(h,g){
 const maps=[],counts=[];for(const p of ps){const f=fib(p,12*Q),m=new Map,ids=new Uint16Array(sites),y=Array.from({length:Q},(_,j)=>f[2*g+12*j]**2n%p);for(let i=0;i<Q;i++)for(let j=0;j<Q;j++){const r=(f[2*h+12*i]+y[j])%p;if(!m.has(r))m.set(r,m.size);ids[i*Q+j]=m.get(r);}maps.push(ids);counts.push(new Uint16Array(m.size));}
 const ff=fib(107n,83),masks=new Set;for(const r of [65,84])for(let a=0;a<2;a++)for(let b=0;b<2;b++){let mask=0;for(let i=a;i<6;i+=2)for(let j=b;j<6;j+=2)if((ff[2*h+12*i]+ff[2*g+12*j]**2n)%107n===BigInt(r))mask|=1<<(3*(i%3)+j%3);if(mask)masks.add(mask);}
 const rows=[],all=Uint16Array.from({length:sites},(_,s)=>s);
 for(const mask of masks){let best=sites,visited=0;
 function visit(ix,live){visited++;const caps=[];for(let f=ix;f<maps.length;f++){let peak=0;counts[f].fill(0);for(const site of live)peak=Math.max(peak,++counts[f][maps[f][site]]);caps.push(peak);}const sum=caps.reduce((a,b)=>a+b,0);if(live.length-sum>=best)return;if(ix===4){best=live.length-sum;return;}
 const tail=sum-caps[0],choices=[];counts[ix].forEach((hits,id)=>{if(hits>0&&live.length-hits-tail<best)choices.push([hits,id]);});choices.sort((a,b)=>b[0]-a[0]);for(const [hits,id]of choices){if(live.length-hits-tail>=best)break;visit(ix+1,live.filter(s=>maps[ix][s]!==id));}}
 visit(0,all.filter(s=>!(mask>> (3*(Math.floor(s/Q)%3)+(s%Q)%3)&1)));rows.push([mask,best,visited]);}
 return [h,g,rows];}
for(let h=0;h<6;h++)for(let g=0;g<6;g++)if(h%3&&g%3)console.log(JSON.stringify(phase(h,g)));

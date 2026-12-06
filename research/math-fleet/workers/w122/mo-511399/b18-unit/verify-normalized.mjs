import {readFileSync} from 'node:fs';
function normalizedScan(A,marks,limit) {
 const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149];
 const gcd=(x,y)=>y?gcd(y,x%y):x, gcdB=(x,y)=>y?gcdB(y,x%y):x;
 const root=x=>{if(x<2n)return x;let s=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const z=(s+x/s)>>1n;if(z>=s)return s;s=z;}};
 const a=BigInt(A),wheel=85085;
 return marks.map((mark,idx)=>{const d=mark.length-1,num=mark.map((v,j)=>BigInt(v)*8n**BigInt(j+1)*a**BigInt(d-j));let den=a**BigInt(d+1),g=num.reduce(gcdB,den);den/=g;const co=num.map(x=>x/g);
 const tables=primes.map(p=>{const P=BigInt(p),sq=new Uint8Array(p),cs=co.map(z=>Number(z%P)),inv=Number(den%P);let di=1;while(di*inv%p!==1)di++;for(let y=0;y<p;y++)sq[y*y%p]=1;const v=new Uint8Array(p);
 for(let i=0;i<p;i++){let x=0;for(let j=d;j>=0;j--)x=(x*i+cs[j])%p;v[i]=sq[(A*x*di+1)%p];}return v;});
 const rr=[];for(let i=0;i<wheel;i++)if(primes.slice(0,5).every((p,j)=>tables[j][i%p]))rr.push(i);
 const hits=[];let survivors=0;
 for(let base=0;base<=limit;base+=wheel)for(const i of rr){const k=base+i;if(k<1||k>limit||gcd(A,k)!==1||k===A)continue;let j=5;while(j<primes.length&&tables[j][k%primes[j]])j++;if(j!==primes.length)continue;survivors++;const b=BigInt(k),n=co.reduceRight((s,c)=>s*b+c,0n);if(n%den)continue;const x=n/den,f=a*x+1n,r=root(f);if(r*r!==f)continue;
 const c=33177600n*b**3n/(a*a)+311040n*b*b/a+969n*b+a, y2=f*(b*x+1n)*(c*x+1n),y=root(y2);if(y*y!==y2)throw Error('transport square failed');hits.push([k,String(x),String(y)]);}
 return {mark:idx,degree:d,survivors,hits};});}
function scanFiber(a,k,seeds,bound){
 const A=BigInt(a),B=BigInt(k),C=33177600n*B**3n/A**2n+311040n*B*B/A+969n*B+A,abc=[A,B,C].sort((u,v)=>u<v?-1:1);
 const sq=n=>{if(n<2n)return n;let y=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(y+n/y)>>1n;if(t>=y)return y;y=t;}};
 const [u,v,w]=abc,W=u*v*w,E=u*v+v*w+w*u,S=u+v+w;
 const pts=new Map([[0n,1n]]);const add=(x,control=false)=>{if(x<=0n||pts.has(x))return;const f=(A*x+1n)*(B*x+1n)*(C*x+1n),y=sq(f);if(y*y===f)pts.set(x,y);else if(control)throw Error('seed mismatch');};
 add(288n/A,true);add(360n/A,true);for(const x of seeds)add(BigInt(x),true);
 if(320n%A===0n)add(320n/A);const d=A*B;if((C-A-B)%d===0n)add((C-A-B)/d,true);
 const start=pts.size-1;
 const ps=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149];
 const T=ps.map(p=>{const m=BigInt(p),R=new Uint8Array(p),z=new Uint8Array(p),ag=Number(A%m),bg=Number(B%m),cg=Number(C%m);for(let j=0;j<p;j++)R[j*j%p]=1;for(let j=0;j<p;j++)z[j]=R[(ag*j+1)*(bg*j+1)%p*((cg*j+1)%p)%p];return z;});
 const wh=5*7*11*13;const residues=[];for(let x=1;x<=wh;x++)if(T[0][x%5]&&T[1][x%7]&&T[2][x%11]&&T[3][x%13])residues.push(x);
 let hits=0;for(let base=0;base<bound;base+=wh)for(const j of residues){const x=base+j;if(x>bound)continue;let i=4;while(i<ps.length&&T[i][x%ps[i]])i++;if(i===ps.length){hits++;add(BigInt(x));}}
 const small=pts.size-1;
 for(let pass=0;pass<4;pass++){const old=[...pts.entries()];for(const [x,y] of old){for(const c of abc){const ab=W/c,Aplus=S-c,bot=ab*(c*x+1n),top=c-Aplus-ab*x;if(top>0&&top%bot===0n)add(top/bot,true);}}
 for(let i=0;i<old.length;i++)for(let j=0;j<=i;j++){const [x,y]=old[i],[z,t]=old[j];for(const sign of i===j?[1n]:[1n,-1n]){const n=i===j?3n*W*x*x+2n*E*x+S:y-sign*t,b=i===j?2n*y:x-z,bot=W*b*b,top=n*n-b*b*(E+W*(x+z));if(top>0n&&top%bot===0n)add(top/bot,true);}}
 if(old.length===pts.size)break;}
 return {A:a,k,c:String(C),start,small,end:pts.size-1,hits,points:[...pts].filter(([x])=>x>0n).map(([x,y])=>[String(x),String(y)])};}
const marks=JSON.parse(readFileSync(new URL('./representatives.json',import.meta.url),'utf8')).points.slice(2).map(p=>p.x);const output=[];for(const a of [1,2,3,4,6,8,9,12,18,24,36,72]){const r=normalizedScan(a,marks,10000000),m=new Map;for(const row of r)for(const [k,x] of row.hits){if(!m.has(k))m.set(k,[]);m.get(k).push(x);}for(const [k,s] of m)output.push(scanFiber(a,k,s,500000));}const distribution={};for(const z of output){distribution[z.end]=(distribution[z.end]||0)+1;}if(output.length!==928||distribution[3]!==496||distribution[4]!==432)throw Error('replay disagreement');console.log(JSON.stringify({models:output.length,distribution}));

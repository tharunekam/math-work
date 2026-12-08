// All oriented three-rhombus charts in a single coarse norm with at most seven physical cross distances.
const Q=(x,y)=>x*x+x*y+y*y,rot=([x,y])=>[-y,x+y],B=[[1,1],[-1,-1],[1,-1],[-1,1]];
const S=[B,B.map(rot),B.map(rot).map(rot)],mod=x=>(x%5+5)%5;
const gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x),can=a=>{const g=a.reduce((g,x)=>gcd(g,x),0)*(a.find(x=>x)<0?-1:1);return g?a.map(x=>x/g):a;};
const sub=(a,b)=>a.map((v,i)=>v-b[i]),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
function pair(i){const F=[...new Map(S[i].flatMap(([x,y])=>S[(i+1)%3].map(([u,v])=>{let a=u-x,b=v-y;const f=[2*a+b,a+2*b,Q(a,b)];return [f.join(),f];}))).values()];
 const lines=new Map();for(let i=0;i<F.length;i++)for(let j=0;j<i;j++){const l=can(sub(F[i],F[j]));if(l[0]||l[1])lines.set(l.join(),l);}
 const all=[...lines.values()],generic=all.filter(l=>{const reps=[];for(const f of F)if(!reps.some(g=>cross(sub(f,g),l).every(x=>!x)))reps.push(f);return reps.length<=7;});
 for(const l of all)for(const m of all){let [x,y,d]=cross(l,m);if(!d)continue;const g=gcd(gcd(x,y),d);x/=g;y/=g;d/=g;if(d%5)continue;
 const vals=F.map(([a,b,c])=>Q(x,y)+(a*x+b*y)*d+c*d*d);
 if(new Set(vals).size<=7&&Math.max(...vals)<=12*d*d&&!generic.some(([a,b,c])=>a*x+b*y+c*d===0))throw Error('uncovered isolated pair');}
 return generic;
}
function residue(L){const [v,w,u]=L.map(([a,b])=>[b,-a]);for(let i=1;i<5;i++)for(let j=1;j<5;j++)if(!mod(v[0]+i*w[0]+j*u[0])&&!mod(v[1]+i*w[1]+j*u[1])&&!mod(Q(...v)-i*i*Q(...w))&&!mod(Q(...v)-j*j*Q(...u))&&mod(v[0]*w[1]-v[1]*w[0]))return true;return false;}
function positions([[a,b,c],[d,e,f],[g,h,k]]){let p;for(let x=-3;x<=3&&!p;x++)for(let y=-3;y<=3;y++)if(a*x+b*y+c===0){p=[x,y];break;}if(!p)throw Error('anchor');
 const D=d*h-e*g;if(!D||!mod(D))throw Error('singular');
 const X=[p[0],b],Y=[p[1],-a],Z=[k-g*X[0]-h*Y[0],-g*X[1]-h*Y[1]],X2=[-f*h-e*Z[0],-e*Z[1]],Y2=[g*f+d*Z[0],d*Z[1]];
 const X1=X.map(w=>D*w),Y1=Y.map(w=>D*w);return {D,V:[[X1,Y1],[X2,Y2],[X1.map((w,i)=>-w-X2[i]),Y1.map((w,i)=>-w-Y2[i])]]};}
function levels({D,V}){const F=new Map();for(let j=0;j<3;j++){const [X,Y]=V[j];for(const [i,k] of S[j])for(const [u,v] of S[(j+1)%3]){const a=X[0]+D*(u-i),b=Y[0]+D*(v-k),c=X[1],d=Y[1],f=[Q(a,b),2*a*c+a*d+b*c+2*b*d,Q(c,d)];F.set(f.join(),f);}}return [...F.values()];}
function roots(f){const [c,b,a]=f;if(!a)return b?[can([c,b,0])]:[];const disc=b*b-4*a*c;if(!Number.isSafeInteger(disc))throw Error('overflow');if(disc<0)return [];const h=Math.floor(Math.sqrt(disc));if(h*h!==disc)return [can(f)];return [...new Map([can([b+h,2*a,0]),can([b-h,2*a,0])].map(p=>[p.join(),p])).values()];}
function key([c,b,a],[C,B,A]){return A?[c*A-a*C,b*A-a*B].join():String(c*B*B-b*B*C+a*C*C);}
const lines=[pair(0),pair(1),pair(2)],charts=[];let combinations=0,admissible=0,exceptional=0;
for(const A of lines[0])for(const B of lines[1])for(const C of lines[2]){const L=[A,B,C];combinations++;if(!residue(L))continue;admissible++;
 const affine=positions(L),F=levels(affine),candidates=new Map();for(let i=0;i<F.length;i++)for(let j=0;j<i;j++)for(const f of roots(sub(F[i],F[j])))if((f[2]||f[1])%5===0)candidates.set(f.join(),f);
 if(F.length>7){for(const f of candidates.values()){exceptional++;if(new Set(F.map(v=>key(v,f))).size<=7)throw Error('isolated triple');}continue;}
 const [[X,Y]]=affine.V,x=X[1],y=Y[1],tags=new Set([0,mod(2*x+y),mod(x+2*y)]).size;
 const collisions=[];for(const f of candidates.values()){if(f[2])throw Error('nonlinear palette collision');const n=-f[0],d=f[1];if(F.every(([a,b,c])=>a*d*d+b*d*n+c*n*n<=12*affine.D**2*d*d))collisions.push(f);}
 charts.push({L,affine,F,tags,collisions});
}
if(combinations!==512||admissible!==80||exceptional!==708||charts.length!==14)throw Error('coverage');
console.log(JSON.stringify({combinations,admissible,exceptional,charts},null,2));

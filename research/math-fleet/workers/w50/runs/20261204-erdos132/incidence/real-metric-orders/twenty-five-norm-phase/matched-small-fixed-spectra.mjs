// Outward-rounded squared-distance catalogues for the stable-F25 three-digit cases.
// All interval entries are integral multiples of 2^-112. No floating-point geometry.
// See THIRTEEN-FOURTEEN-EXTRAS.md for the normalization and input classifications.
import { pathToFileURL } from "node:url";
const S=1n<<112n, I=x=>[BigInt(x)*S,BigInt(x)*S],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mn=(...x)=>x.reduce((p,q)=>p<q?p:q),mx=(...x)=>x.reduce((p,q)=>p>q?p:q),fd=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),cd=(a,b)=>-fd(-a,b);
function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return[fd(mn(...v),S),cd(mx(...v),S)];}
function sq(a){if(a[0]<=0n&&a[1]>=0n)return[0n,cd(mx(a[0]*a[0],a[1]*a[1]),S)];return mul(a,a);}
function div(a,b){if(b[0]<=0n)throw Error("positive denominator required");return mul(a,[fd(S*S,b[1]),cd(S*S,b[0])]);}
function rootFloor(x){if(x<2n)return x;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function sqrt(a){if(a[1]<0n)return null;const L=rootFloor(mx(0n,a[0])*S),R=rootFloor(a[1]*S);return[L,R+(R*R===a[1]*S?0n:1n)];}
const intersects=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
function heptagonRoot(){let lo=S,hi=2n*S;while(hi-lo>1n){const z=(lo+hi)/2n,p=z*z*z+z*z*S-2n*z*S*S-S*S*S;if(p<0n)lo=z;else hi=z;}return[lo,hi];}
const hept=heptagonRoot(),phiSquared=div(add(I(3),sqrt(I(5))),I(2));
function catalogue(kind, upper, exactLongest, seenD, limit=Array.isArray(kind)?9:8,oneExtra=false) {
 const unknown=oneExtra||kind==="unknown"||kind==="pentagonShorts",P=Array.isArray(kind)?kind:exactLongest?[I(1),upper,exactLongest]:kind==="hexagon"?[I(1),I(3),I(4)]:unknown?[I(1),upper||phiSquared]:[I(1),add(I(2),hept),sq(add(I(1),hept))];
 const top=oneExtra?P.length:unknown?2:P.length-1;
 const lower=oneExtra?P.at(-1)[0]:unknown?P[1][0]:null;
 const results=Array.from({length:limit+1},()=>new Map());
 for(let ac=0;ac<P.length;ac++){
  const A=P[ac],fourA=mul(I(4),A),X=[[I(0),I(0)],[mul(I(2),A),I(0)]];
  for(const b of P)for(const c of P){const x=add(sub(b,c),A),y=sqrt(sub(mul(fourA,b),sq(x)));if(!y)continue;
   X.push([x,y]);if(y[1]>0n)X.push([x,neg(y)]);
  }
  const E=X.map((p,i)=>X.map((q,j)=>{
   if(i===j)return null;const d=div(add(sq(sub(p[0],q[0])),sq(sub(p[1],q[1]))),fourA);
   const kinds=P.flatMap((z,k)=>intersects(z,d)?[k]:[]);
   if(unknown&&i>=2&&j>=2&&d[1]>lower)kinds.push(top);
   return kinds.length?{kinds,d}:null;
  }));
  const path=[0,1],counts=Array(top+1).fill(0);counts[ac]=1;
  const painted=X.map(()=>Array(X.length).fill(-1));painted[0][1]=painted[1][0]=ac;
  function search(start,D){
   const n=path.length;if(seenD&&unknown&&n===6&&counts[2]===2)seenD.set(D.join(),D);
   let odd=false;const sign=new Map();
   for(const v of path)if(!sign.has(v)){sign.set(v,0);const queue=[v];for(let j=0;j<queue.length;j++)for(const w of path){
    const z=queue[j];if(z===w||painted[z][w]!==top)continue;
    if(!sign.has(w)){sign.set(w,1-sign.get(z));queue.push(w);}else if(sign.get(w)===sign.get(z))odd=true;
   }}
   const q=[...counts,odd?1:0];results[n].set(q.join(),q);
   if(n===limit)return;
   for(let x=start;x<X.length;x++){
    const prev=[...path];if(prev.some(v=>!E[x][v]))continue;
    function assign(j,range){if(j===prev.length){path.push(x);search(x+1,range);path.pop();return;}
     const v=prev[j],e=E[x][v];for(const k of e.kinds){let R=range;
      if(oneExtra&&k===top&&counts[top]>=1)continue;
      if(unknown&&k===top){R=[mx(range[0],e.d[0]),mn(range[1],e.d[1])];if(R[0]>R[1])continue;}
      painted[x][v]=painted[v][x]=k;counts[k]++;assign(j+1,R);counts[k]--;painted[x][v]=painted[v][x]=-1;
     }
    }assign(0,D);
   }
  }search(2,[0n,100n*S]);
 }return results.map(M=>[...M.values()]);
}

export {catalogue, I, add, sub, mul, div, sqrt, phiSquared};
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const catalogues = Object.fromEntries(
  ["hexagon", "heptagon", "pentagonShorts"].map(name => [name, catalogue(name)])
);
const cases = [];
for (const shape of [[4, 6, 7], [5, 5, 7], [5, 6, 6]]) {
  for (const [name, rows] of Object.entries(catalogues)) {
    if ((shape[2] === 7) === (name === "pentagonShorts")) continue;
    const survivors = [];
    function visit(chosen) {
      const i = chosen.length;
      if (i === shape.length) {
        const sums = [0, 1].map(k => chosen.reduce((n, row) => n + row[k], 0));
        if (sums.some(n => n < 18)) return;
        if (chosen.some(row => row[3]) && chosen.filter(row => row[2] > 0).length > 1) return;
        survivors.push(chosen);
        return;
      }
      const allowed = name !== "pentagonShorts" ? rows[shape[i]]
        : (i === 0 ? [[5, 5, 0, 0]] : rows[6].filter(row => row[2] === 2));
      for (const row of allowed) visit([...chosen, row]);
    }
    visit([]);
    cases.push({shape, name, survivors});
  }
}
console.log(JSON.stringify({catalogues, cases}, null, 2));
if (cases.some(c => c.survivors.length > 0)) throw Error("Unresolved profile");
}

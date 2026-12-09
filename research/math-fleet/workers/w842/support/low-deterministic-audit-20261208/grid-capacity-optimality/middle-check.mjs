import fs from 'node:fs';
const rows=JSON.parse(fs.readFileSync(new URL('../middle-modular-grid/original-projection.json',import.meta.url),'utf8'));
const gcd=(x,y)=>y?gcd(y,x%y):x;
let sum=0,max=0;
if(rows.length!==182)throw Error('row count');
for(const [m,c,h,a,b,r,q0] of rows){
  let sq=0,rect=0;
  const ell=Math.ceil((m-h-r)/a);
  for(let q=Math.max(2,r-1,Math.ceil(Math.sqrt(b)));q<ell;q++){
    let w=q;
    for(let d=1;d<=r-2;d++)w=Math.min(w,q/gcd(q,d));
    let D=1;
    for(let d=1;d<=Math.max(1,r-2);d++)if(q%d===0)D=d;
    if(w*D!==q)throw Error('capacity formula');
    if(!sq&&w===q)sq=q;
    if(!rect&&q*w>=b)rect=q;
    if(sq&&rect)break;
  }
  if(!sq||sq!==rect)throw Error('unexpected optimum');
  sum+=rect;max=Math.max(max,rect);
}
if(sum!==17486||max!==167)throw Error('summary');
console.log(JSON.stringify({rows:rows.length,sum,max}));

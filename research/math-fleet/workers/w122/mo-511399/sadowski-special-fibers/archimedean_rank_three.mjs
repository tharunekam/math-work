import { check, sqrtFloor, ellipticRatios, latticeLower } from './archimedean_tools.mjs';

function generators(t,s){
 const b=12n*t+7n,c=12n*t*t+19n*t+8n,A=b*c;
 const points=[0n,4n*t+1n,(21n*t+13n+3n*s)/2n].map(x=>{const y2=(1n+x)*(1n+b*x)*(1n+c*x);const y=sqrtFloor(y2);check(y*y===y2,'Sadowski section');return [String(A*x),String(A*y)];});
 return {parameter:String(t),b:String(b),c:String(c),points};
}
function independent(g){
 const b=BigInt(g.b),c=BigInt(g.c),roots=[-b,-c,-b*c];
 const e=[...g.points.map(x=>BigInt(x[0])),roots[0],roots[1]];
 const basis=[],rows=[];
 for(let p=3;p<2000;p+=2){
  if(Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).some(q=>p%q===0))continue;
  const mod=n=>Number((n%BigInt(p)+BigInt(p))%BigInt(p));
  const rs=roots.map(mod);if(new Set(rs).size!==3)continue;
  const square=new Set(Array.from({length:p},(_,k)=>k*k%p));
  for(let c=0;c<2;c++){
   let mask=0;for(let i=0;i<e.length;i++){let v=mod(e[i]-roots[c]);if(!v){const other=rs.filter((r,j)=>j!==c);v=(rs[c]-other[0])*(rs[c]-other[1]);v=(v%p+p)%p;}
    if(!square.has(v))mask|=1<<i;}
   let v=mask;for(let j=0;j<5;j++)if(v&(1<<j)){if(basis[j])v^=basis[j];else{basis[j]=v;rows.push([p,c,mask]);break;}}
   if(rows.length===5)return rows;
  }
 }
 throw Error('independence not established');
}

const rows = [];
for (const [t,s] of [[213158159n,1224500402n],[450616248767n,2588593270594n]]) {
    const g = generators(t,s);
    const row = {parameter:g.parameter, coefficients:["1",g.b,g.c], points:g.points};
    const angles = ellipticRatios(row,1500,20);
    row.independentCharacters = independent(g);
    row.runs = [[1225,300],[160,35]].map(([digits,height])=>latticeLower(angles,digits,height));
    rows.push(row);
}
process.stdout.write(JSON.stringify(rows,null,2)+'\n');

import { readFileSync } from "node:fs";

function verifyNineReal(stage,p){
 const D=1000000n;if(p.denominator!==1000000||stage!==p.stage||!Number.isInteger(stage)||stage<0||stage>4)throw Error("parameters");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,d)=>{if(d===0n)throw Error("denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];};
 const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 function poly(a,b,c,l,h){let z=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){let v=rat(-b,2n*a);if(cmp(l,v)<0&&cmp(v,h)<0)z=min(z,at(a,b,c,v));}return z;}
 const m=9n,zero=[0n,1n],left=[9n,50n],right=[23n,100n],breaks=Array.from({length:8},(_,i)=>[1n,BigInt(i+2)]),P=p.profiles.map(e=>e.map(BigInt));if(!P.length||P.some(x=>x.length!==10||x.some(z=>z<1n||z>9n)))throw Error("profile");
 const pop=Array.from({length:512},(_,n)=>n.toString(2).replaceAll("0","").length),pairs=[];let checks=0;
 for(let E=0;E<512;E++)for(let F=0;F<512;F++)if((E&~F)&&(F&~E)){
  const h=pop[E&~F],rare=h===5&&pop[E]===5&&pop[F]===1;
  const allow=stage===0||stage===4||h<=4||stage===2&&h===5||stage===3&&rare;
  if(allow)for(let profile of P){if(BigInt(h)>profile[pop[E]]&&BigInt(h)>profile[pop[F]])throw Error("underpriced path");checks++;}
  if(stage===1&&h===4||stage===2&&h===5&&!rare||stage===3&&rare||stage===4&&h>=6)pairs.push([E,F]);
 }
 let last=stage===0?zero:left,charts=0,patterns=0,bonuses=0,margin=null;
 for(const[L,H,mode,qq,gg]of p.charts){const l=L.map(BigInt),h=H.map(BigInt),q=qq.map(BigInt),G=BigInt(gg);
  if(cmp(last,l)!==0||cmp(l,h)>=0||l[1]<=0n||h[1]<=0n||q.length!==9||q.some(z=>z<0n||z>6n*D)||!Number.isInteger(mode)||mode<0||mode>=P.length||G<0n||stage===0&&G!==0n)throw Error("chart");
  if(breaks.some(v=>cmp(l,v)<0&&cmp(v,h)<0))throw Error("breakpoint");
  const sb=cmp(h,[1n,m])<=0?1n:0n,slacks=[];
  for(let E=0;E<512;E++){let k=0n,J=0n,Q=0n;for(let i=0;i<9;i++)if(E&(1<<i)){k++;Q+=q[i];for(let j=i+1;j<9;j++)if(!(E&(1<<j)))J++;}
   let d=m-k,on=d===0n||cmp(h,[1n,d])<=0?1n:0n,R=P[mode][Number(k)];const z=poly(D*(3n*on*d*d*R+8n*J-3n*m*m*sb*R),D*R*(-6n*on*d+6n*m*sb)-R*Q,3n*D*R*(on-sb),l,h);if(z[0]<0n)throw Error("row");slacks.push(rat(z[0],z[1]*R));patterns++;}
  for(const [E,F] of pairs){const a=slacks[E],b=slacks[F];if(a[0]*b[1]+b[0]*a[1]<G*a[1]*b[1])throw Error("pair");bonuses++;}
  const den=12n*D*D,qs=q.reduce((s,x)=>s+12n*D*x-x*x,0n)+12n*D*G;
  let z=poly(243n*den*sb,qs-54n*den*sb,(3n*sb-1n)*den,l,h);if(z[0]<0n)throw Error("objective");const g=rat(z[0],z[1]*den);margin=margin===null?g:min(margin,g);last=h;charts++;
 }
 if(cmp(last,stage===0?left:right)!==0)throw Error("coverage");return {stage,charts,possible_witnesses:pairs.length,all_row_budgets:patterns,pair_budgets:bonuses,price_admissibility_tests:checks,minimum_exact_margin:margin.map(String)};
}

const packets = JSON.parse(readFileSync(new URL("./nine-real-charts.json", import.meta.url), "utf8"));
if (packets.length !== 5) throw Error("missing case");
console.log(JSON.stringify(packets.map((packet, i) => verifyNineReal(i, packet)), null, 2));

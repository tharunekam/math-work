// Run with Node >=18. Exact elementary-symmetric selection and parent restoration.
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function add([a,b],[c,d]){const n=a*d+b*c,z=b*d,g=gcd(n,z);return[n/g,z/g];}
function score(ws,J){
 const s=ws.reduce((q,w)=>q+w,0);let sum=[0n,1n];
 function rec(pos,count,used,product){
  if(count===J){let factorial=1n;for(let i=2n;i<=BigInt(J);i++)factorial*=i;
   sum=add(sum,[factorial*product,BigInt(s-used+4*J)**BigInt(J)]);return;}
  for(let i=pos;i<ws.length;i++)if(ws[i])rec(i+1,count+1,used+ws[i],product*BigInt(ws[i]));
 }
 rec(0,0,0,1n);return sum;
}
const groups=[];
for(let J=1;J<=3;J++){
 let tested=0,positive=0;
 for(let n=1;n<=12;n++)for(let n1=0;n1<=n;n1++)for(let n2=0;n2<=n-n1;n2++)for(let n4=0;n4<=n-n1-n2;n4++){
  const ws=[...Array(n1).fill(1),...Array(n2).fill(2),...Array(n4).fill(4),...Array(n-n1-n2-n4).fill(0)];
  const s=ws.reduce((a,b)=>a+b,0),[p,q]=score(ws,J);
  if(p>q)throw Error('parent multiplicity');
  tested++;
  if(s>=8*J){if(p*3n**BigInt(J)<q)throw Error('selection lower bound');positive++;}
 }
 groups.push({J,tested,with_mass_above_twice_J:positive});
}
console.log(JSON.stringify({weight_denominator:4,selection_checks:groups},null,2));

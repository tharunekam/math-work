'use strict';
function audit(row) {
 const H=row.at(-1),m=row.length,d=m-1,visited=new Set(row),records=[],left=x=>2*x<=H;
 function hit(x){if(x<0||x>H||visited.has(x))throw Error(JSON.stringify([row,x]));visited.add(x);}
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++)hit(row[i]+row[k]-row[j]);
 const order=row.slice().sort((x,y)=>Math.min(x,H-x)-Math.min(y,H-y)||x-y);let l=0,r=0,energy=0;
 for(let i=0;i<m;i++){energy+=(l-r)**2;const z=order[i];for(let j=0;j<i;j++)for(let k=j+1;k<i;k++){
   const a=order[j],b=order[k];if(left(a)!==left(b))continue;
   hit(z+(left(a)?1:-1)*Math.abs(b-a));}
   if(left(z))l++;else r++;}
 energy+=(l-r)**2;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){const a=row[i],b=row[j];if(left(a)===left(b))hit(left(a)?2*b-a:2*a-b);}
 let lower=6*d**3+3*d**2+15*d-6+6*energy;
 if(24*(visited.size-1)!==lower||lower>24*H)throw Error('endpoint identity');
 return {sites:m,diameter:H,reserved:visited.size,imbalanceEnergy:energy,slack:H+1-visited.size};
}
function run(cap){let count=0,bySize=[],minSlack=[];function rec(a,p,t){let r=audit(a);count++;bySize[a.length]=(bySize[a.length]||0)+1;
 minSlack[a.length]=Math.min(minSlack[a.length]??Infinity,r.slack);
 for(let x=a.at(-1)+1;x<=cap;x++){let next=new Set(t),good=true,v;
 const vals=[3*x,...a.map(y=>2*x+y),...p.map(y=>x+y)];for(v of vals){if(next.has(v)){good=false;break}next.add(v)}
 if(good)rec([...a,x],[...p,...a.map(v=>v+x),2*x],next)}}
 rec([0],[0],new Set([0]));return {cap,normalizedSubsets:count,bySize,minSlack};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||36)),null,2));
if(typeof module!=='undefined')module.exports={audit,run};

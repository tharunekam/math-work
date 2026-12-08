import {readFileSync} from "node:fs";
function coarseHeavy(s,t,shape){
 const w=[...Array(s-shape.length).fill(1),...shape],n=s+t,m=w.pop(),P=w.reduce((a,b)=>a+b,0),other=(()=>{let e=0;for(let i=0;i<w.length;i++)for(let j=0;j<i;j++)e+=w[i]*w[j];return e;})();
 const total=Math.floor((m*P+other)/(n+1)),p=[...w].sort((a,b)=>b-a),prefix=[0];for(const x of p)prefix.push(prefix.at(-1)+x);
 const normMin=s>=8?4:s>=6?3:s>=4?2:1;
 // Norms are ordered as opposing pairs (1,4) and (2,3).
 for(let x=0;x<=6;x++)for(let y=0;y<=x;y++)for(let z=0;z<=x;z++){
  const v=s-1-x-y-z;if(v<0||v>z||z===x&&v>y)continue;
  const counts=[x,y,z,v],lo=counts.map(c=>c>=3?Math.ceil(Math.sqrt(m)):c>0?1:0);
  const q=[];function visit(i,left){
   if(i===4){
    if(q.filter(x=>x>0).length<normMin)return false;
    for(let j=0;j<4;j++)for(let k=0;k<j;k++)if(counts[k]&&counts[j]){
     const col=(j^1)===k&&counts[j]<=2&&counts[k]<=2;
     if((col?2:1)*q[j]*q[k]<m)return false;}
    return true;
   }
   const upper=Math.min(left,Math.floor((m*prefix[counts[i]]+other)/(n+1)));
   for(let u=lo[i];u<=upper;u++){q.push(u);if(visit(i+1,left-u))return true;q.pop();}
   return false;
  }if(visit(0,total))return true;
 }return false;
}
for(const line of readFileSync(process.argv[2],"utf8").split(/\r?\n/)){
 if(!line.startsWith("profile "))continue;
 const [_,t,s,p]=line.split(" "),w=p.split(",").map(Number);
 if(Number(s)<6||w.at(-1)<20||coarseHeavy(Number(s),Number(t),w))console.log(line);
}

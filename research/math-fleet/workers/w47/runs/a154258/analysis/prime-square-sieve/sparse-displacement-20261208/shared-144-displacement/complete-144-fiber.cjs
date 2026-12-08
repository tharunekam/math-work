function complete144(roots){
 const height=27444067*144, f=[0,1];while(f.at(-1)<=2*height+400)f.push(f.at(-1)+f.at(-2));
 const all=new Map(),lines=new Map();
 function add(m,h,label){if(!m.has(h))m.set(h,[]);m.get(h).push(label)}
 for(let i=2;f[i]<=height;i++)for(let j=2;f[j]**2<=height;j++)if(f[i]%2||f[j]%2)add(all,f[i]+f[j]**2,[i,j]);
 for(let j=2;f[j]**2<=2*height;j++){add(lines,233+f[j]**2,[13,j,11,j]);add(lines,377+f[j]**2,[14,j,13,j]);if(j>=4&&f[j]%2)add(lines,144+f[j]**2,[12,j,2*j-2,j-2]);}
 for(let i=2;f[i]<=2*height;i++)add(lines,f[i]+169,[i,7,i,5]);
 for(const [u,ws] of lines)for(const [i,j,s,t] of ws){if(f[i]+f[j]**2!==u||f[s]+f[t]**2+144!==u||!(f[i]%2||f[j]%2)||!(f[s]%2||f[t]%2))throw Error("invalid line")}
 const fiber=[...all].filter(([u])=>all.has(u-144)).map(([u])=>u).sort((a,b)=>a-b);
 const exceptions=fiber.filter(u=>!lines.has(u)).map(u=>({offset:u,original:all.get(u),alternative:all.get(u-144)}));
 const full=fiber.filter(z=>z<=2000000);let total=0,prior=0,added4=0,extra=0,largest,groups=Array.from({length:10},()=>[0,0,0]);
 for(const [m,p,old] of roots){let covered=full.filter(x=>x<=2*m),theFour=covered.filter(x=>lines.has(x)),three=theFour.filter(x=>lines.get(x).some(l=>l[0]!==12||l[1]===7&&l[2]===12&&l[3]===5));
 if(three.length!==old||p!==m*m+144)throw Error("old coverage mismatch at root "+m);
   prior+=old;added4+=theFour.length-old;extra+=covered.length-theFour.length;total+=covered.length;largest=[m,p,covered.length];
   const g=groups[Math.floor(m/100000)];g[0]++;g[1]+=old;g[2]+=covered.length;}
 return {height,finite_exception_count:exceptions.length,exceptions,roots:roots.length,prior,added4,extra,total,largest,groups,finite_inputs_through_2000000:full,exit:0};
}
const fs=require("node:fs"),path=require("node:path");const rows=fs.readdirSync(__dirname).filter(n=>n.startsWith("true-prime-roots-")).sort().flatMap(n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8")));console.log(JSON.stringify(complete144(rows),null,2));

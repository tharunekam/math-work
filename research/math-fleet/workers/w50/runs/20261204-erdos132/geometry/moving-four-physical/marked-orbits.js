'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a;
function modelOrbits(m,M,sources){
 const pins=M.pins,h=M.torsion,mod=a=>((a%h)+h)%h,L=[],hue=[];
 function color(i,j){if(!i)return 'radius';let a=pins[i-1][0]-pins[j-1][0],b=mod(pins[i-1][1]-pins[j-1][1]);
  if(!a&&(6*b===h||6*(h-b)===h))return 'radius';if(a<0||(!a&&b>mod(-b))){a=-a;b=mod(-b);}return a+','+b;}
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const c=color(i,j);if(!hue.includes(c))hue.push(c);L.push([i,j,hue.indexOf(c)]);}
 if(hue.length!==4)throw Error('marked palette');
 const bank=new Map(sources.map(z=>[z.chart,z])),orbits=new Map();
 for(const z of sources){const choices=[];
  for(const e of [1,-1])for(let k=0;k<h;k++)if(gcd(k,h)===1)for(let c=0;c<h;c++)for(const target of pins){
   const u=target[0]-e*pins[0][0],v=mod(target[1]-k*pins[0][1]-c*pins[0][0]);
   const perm=[0,...pins.map(([a,b])=>pins.findIndex(([x,y])=>x===e*a+u&&y===mod(c*a+k*b+v))+1)];
   if(perm.slice(1).includes(0))continue;const huePerm=[];
   for(const [a,b,q] of L){const c=hue.indexOf(color(Math.min(perm[a],perm[b]),Math.max(perm[a],perm[b])));if(c<0)throw Error('hue transport');
    if(huePerm[q]!==undefined&&huePerm[q]!==c)throw Error('hue conflict');huePerm[q]=c;}
   const [type,a,b]=z.chart.split('-');const name=type==='circle'?'circle-'+perm[+a]+'-'+huePerm[+b]:'axis-'+[perm[+a],perm[+b]].sort((a,b)=>a-b).join('-');
   if(bank.get(name)?.colors!==z.colors)throw Error('chart transport');
   choices.push({chart:name,epsilon:e,phaseShift:c,cyclotomicPower:k,rotation:[u,v],perm});
  }
  choices.sort((a,b)=>a.chart.localeCompare(b.chart)||b.epsilon-a.epsilon||a.phaseShift-b.phaseShift);
  const t=choices[0];if(!orbits.has(t.chart))orbits.set(t.chart,{model:m,chart:t.chart,colors:z.colors,originalUnitCircle:t.chart==='circle-0-0',images:[]});
  orbits.get(t.chart).images.push({from:z.chart,transport:t});
 }
 return [...orbits.values()].sort((a,b)=>a.chart.localeCompare(b.chart));
}
module.exports={modelOrbits};

function validate(source, setup) {
 const keys=new Set(),orders=new Set(), counts={};let leaves=0;
 const u=[0,1,2,3,4,5,6,7],pairs=u.flatMap((j)=>u.slice(0,j).map(i=>[i,j])),edge=(a,b)=>Math.max(a,b)*(Math.max(a,b)-1)/2+Math.min(a,b);
 for(const [,tag,nums] of source.matchAll(/\(\.(cover|matching|triangleEdge|four|cycle) ([0-7](?: [0-7])+)\)/g)){
   leaves++;const w=nums.split(" ").map(Number);const k=tag+" "+nums;
   if(keys.has(k))continue;
   keys.add(k);counts[tag]=(counts[tag]||0)+1;
   const rem=u.filter(i=>!w.includes(i)), [a,b,c,d,e,f]=w;
   const perm=tag==="cover"?[...rem,...w]:tag==="cycle"?[a,c,e,b,d,...rem]:[...w,...rem];
   if(perm.length!==8||new Set(perm).size!==8)throw Error(k+" perm");
   const facts=new Map();
   function add(i,j,b){facts.set(edge(i,j),b)}
   if(tag==="cover")for(const[i,j]of pairs){if(!w.includes(i)&&!w.includes(j))add(i,j,false)}
   if(tag==="matching")for(const[i,j]of[[a,b],[c,d],[e,f]])add(i,j,true);
   if(tag==="triangleEdge")for(const[i,j]of[[a,b],[b,c],[c,a],[d,e]])add(i,j,true);
   if(tag==="four")for(const i of w)for(const j of w)if(i<j)add(i,j,true);
   if(tag==="cycle"){const es=[[a,b],[b,c],[c,d],[d,e],[e,a]].map(p=>edge(...p));for(const[i,j]of pairs)add(i,j,es.includes(edge(i,j)))}
   const colors={matching:[0,0,1,1,2,2,3,4],triangleEdge:[0,0,0,1,1,2,3,4],four:[0,0,0,0,1,2,3,4]};
   for(const i of u)for(const j of u){if(i===j)continue;const ij=[Math.min(i,j),Math.max(i,j)].join(",");
    const want=tag==="cover"?(i<6&&j<6?false:undefined):tag==="cycle"?["0,2","0,3","1,3","1,4","2,4"].includes(ij):colors[tag][i]===colors[tag][j]?true:undefined;
    if(want!==undefined&&facts.get(edge(perm[i],perm[j]))!==want)throw Error(k+" "+ij);
   }
 }
 for(const[,nums]of source.matchAll(/\(\.renumber \[([0-7](?:,[0-7])+)\]\)/g)){const o=nums.split(",").map(Number);if(new Set(o).size!==8)throw Error("bad:"+nums);for(const[i,j]of pairs){const[a,b]=pairs[edge(i,j)];if(edge(o[a],o[b])!==edge(o[i],o[j]))throw Error("bad:"+nums)}orders.add(nums)}
 return{leaves,distinct:keys.size,counts,renumberings:orders.size};
}
const fs=require("node:fs"),path=require("node:path");
for (const file of ["EightGraph","AllEightGraphs"]) console.log(file,validate(fs.readFileSync(path.join(__dirname,file+".lean"),"utf8")));

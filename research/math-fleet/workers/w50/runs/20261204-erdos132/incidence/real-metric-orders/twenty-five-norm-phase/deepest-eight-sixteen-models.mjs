// Fixed-palette three-neighbor test and all 136 stable sixteen-site model palettes.
import {readFileSync} from "node:fs";
const models=JSON.parse(readFileSync(new URL("complete-sixteen.json",import.meta.url),"utf8")).models;
const inventories={};
for(const model of models){
 const X=model.split(";").map(p=>p.split(",").map(Number)),f={};
 for(let i=0;i<X.length;i++)for(let j=0;j<i;j++){const x=X[i][0]-X[j][0],y=X[i][1]-X[j][1],h=x*x+x*y+y*y;f[h]=(f[h]||0)+1;}
 const p=Object.keys(f).map(Number).sort((a,b)=>a-b),k=p.join(",");
 (inventories[k]??=[]).push(f[12]);
 for(const u of p)for(const v of p)for(const w of p)if(12*(2*u*v+2*u*w+2*v*w-u*u-v*v-w*w)===u*v*w)throw Error("three neighbors at square twelve");
}
const byPalette=Object.entries(inventories).map(([palette,f])=>({palette,count:f.length,min:Math.min(...f),max:Math.max(...f)}));
const seven=inventories["1,3,4,7,9,12,13"];
if(byPalette.length!==4||seven.length!==2||seven.slice().sort().join()!=="4,6"||models.length!==136)throw Error("sixteen-site inventory");
console.log(JSON.stringify(byPalette));

import { readFileSync } from "node:fs";
import { capacitySupport, capacityGeometry } from "./cell-capacity.mjs";

function testCapacity(solver, trials=1300){
 let seed=4190003;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let positive=0,negative=0,assignments=0,strictSupports=0;
 for(let t=0;t<trials;t++){
   const n=2+rnd(4),m=2+rnd(7),cap=Array(n).fill(0),masks=[],counts=new Map();
   for(let j=0;j<m;j++){cap[rnd(n)]++;const q=1+rnd((1<<n)-1);masks.push(q);counts.set(q,(counts.get(q)??0)+1)}
   const groups=[...counts].map(([mask,count])=>({mask,count}));
   const truth=new Map(groups.map(x=>[x.mask,0])),assignment=[];let solutions=0;
   function walk(j){
     if(j===m){solutions++;for(let k=0;k<m;k++)truth.set(masks[k],truth.get(masks[k])|1<<assignment[k]);return}
     for(let i=0;i<n;i++)if(cap[i]&&(masks[j]>>>i&1)){cap[i]--;assignment[j]=i;walk(j+1);cap[i]++}
   }
   walk(0);assignments+=solutions;const actual=solver(groups,cap);
   if(actual.possible!==!!solutions)throw Error("Incorrect flow feasibility");
   if(solutions){
     positive++;
     if(groups.some((g,j)=>truth.get(g.mask)!==actual.supported[j]))throw Error("Incorrect individual support");
     strictSupports+=groups.filter((g,j)=>g.mask!==actual.supported[j]).length;
   }else{
     negative++;const target=masks.filter(m=>(m&~actual.mask)===0).length;
     if(target!==actual.required||actual.required<=actual.capacity)throw Error("Invalid Hall obstruction");
   }
 }
 return{trials,positive,negative,assignments,strictSupports,seed:4190003};
}

function controlCellGeometry(boards,geometry,assign){
 let seed=422331;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const rows=[];
 for(let b=0;b<boards.length;b++){
   const tiles=boards[b],side=102,labels=tiles.map(t=>t[0]);
   const cover=new Uint8Array(side*side);for(const [k,x,y,w,h] of tiles){
     if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>side||y+h>side)throw Error("Invalid known control");
     for(let u=x;u<x+w;u++)for(let v=y;v<y+h;v++)if(cover[v*side+u]++)throw Error("Known control overlaps");
   }
   if(cover.some(x=>x!==1))throw Error("Known control has uncovered cells");
   for(const radius of [0,1,3,7,15,25]){
     const hints=tiles.map(([k,x,y])=>[k,x+rand(2*radius+1)-radius,y+rand(2*radius+1)-radius]);
     const domains=[0,1].map(a=>labels.map((k,i)=>[0,1].map(r=>{
       const span=k+(a===0?r:1-r),center=hints[i][1+a],lo=Math.max(0,center-radius),hi=Math.min(side-span,center+radius);
       return hi<lo?"0":(((1n<<BigInt(hi-lo+1))-1n)<<BigInt(lo)).toString(16);
     })));
     const rv=geometry(labels,side,domains,assign,true);
     if(!rv.possible||tiles.some(([k,x,y,w],i)=>!rv.poses[i].some(([a,b,r])=>a===x&&b===y&&r===w-k)))throw Error("A known physical pose was eliminated");
     rows.push({b,radius,tiles:tiles.length,classes:rv.classes,restrictedClasses:rv.restrictedClasses});
   }
 }
 return rows;
}

const controls = JSON.parse(readFileSync(new URL("../skyline-component-color-and-inventory.json", import.meta.url), "utf8"));
const boards = controls.knownPositiveSquares.map(row => row.tiles);
const abstract = testCapacity(capacitySupport);
const physical = controlCellGeometry(boards, capacityGeometry, capacitySupport);
console.log(JSON.stringify({ abstract, physical }, null, 2));

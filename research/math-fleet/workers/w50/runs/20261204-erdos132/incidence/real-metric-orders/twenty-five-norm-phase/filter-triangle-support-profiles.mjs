import {readFileSync} from "node:fs";
import {residual} from "./classified-inner-spectra.mjs";
// For b=1,2,3 permitted incident norm banks and R rhombi, these maxima
// count the possible triangular digits including R. See mixed-bank-shell-max.mjs.
const mixedMax=[[],[0,7,4,3],[0,13,8,6,5,5],[0,19,15,12,10,8,7,7]];
const bankCount=n=>n>=8?4:n>=6?3:n>=4?2:n>=2?1:0;
function fourSiteFilter(s,t,shape) {
 const n=s+t,E=shape.reduce((a,m)=>a+m*(m-1)/2,0);
 if(shape.at(-1)!==4||E>=2*(n+1))return false;
 const four=shape.filter(m=>m===4).length,three=shape.filter(m=>m===3).length;
 const maxShort=shape.reduce((a,m)=>a+[0,0,1,3,5][m],0);
 const deficit=maxShort-(n+1);
 if(deficit<0)return true;
 const first=Math.max(0,four-deficit);
 const rhombi=first>=1?four:0;
 const triangles=rhombi+Math.max(0,three-deficit);
 const mixed=rhombi?([1,2,3].find(b=>(mixedMax[b][rhombi]||0)>=triangles)??4):0;
 const ordinary=4*bankCount(triangles)+bankCount(rhombi)+mixed+(s>=8?4-bankCount(triangles):0);
 const large=rhombi>=11?36:rhombi>=8?33:rhombi>=6?(s>=8?22:21):rhombi>=5?15+(s>=8?2:0):0;
 return Math.max(ordinary,large)*(n+1)>n*(n-1)/2-E;
}
for(const line of readFileSync(process.argv[2],"utf8").split(/\r?\n/)){
 if(!line.startsWith("profile "))continue;
 const [_,t0,s0,raw]=line.split(" "),t=Number(t0),s=Number(s0),shape=raw.split(",").map(Number);
 if(s<=5){console.log(line);continue;}
 const full=[...Array(s-shape.length).fill(1),...shape];
 if(residual(full,process.argv.includes("--g8")||(process.argv.includes("--g7")?"g7":false)).possible&&!fourSiteFilter(s,t,shape))console.log(line);
}

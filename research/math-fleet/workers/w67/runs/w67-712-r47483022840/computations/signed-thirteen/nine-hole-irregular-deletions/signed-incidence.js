function signedIncidences(a,b,intersection){
 const n=13,base=Array.from({length:9},(_,i)=>i),vtx=Array.from({length:13},(_,i)=>i),pop=new Uint8Array(8192);for(let m=1;m<8192;m++)pop[m]=(m&1)+pop[m>>1];
 const A=(1<<a)-1,B=(1<<intersection)-1|((1<<(b-intersection))-1)<<a,edges=[];for(let m=0;m<512;m++)if(pop[m]===2)edges.push(m);
 const points=[A,B],cap=base.map(i=>3-(A>>i&1)-(B>>i&1)),k=16-a-b,stats={edgeStates:0,finished:0,admissible:0},examples=[];
 const score=(n,h)=>{let e;switch(n){case 0:case 1:case 2:e=0;break;case 3:e=h?0:1;break;case 4:e=3;break;case 5:e=7;break;case 6:e=14;break;case 7:e=h?23:22;break;case 8:e=Math.min(36,34+h);break;case 9:e=Math.min(54,48+2*h);break;case 10:e=[66,68,70,72,74,73,75][Math.min(6,h)];break;case 11:e=[89,92,94,96,98,100,100,101,101,102][Math.min(9,h)];break;case 12:e=[120,122,123,126,127,128,130,131,132,132,134,134,136][Math.min(12,h)];break;case 13:e=170;break;}return e-h;};
 const one=new Uint16Array(8192),two=new Uint16Array(8192),three=new Uint16Array(8192);
 function hereditary(v){const word=points[v],bit=1<<v;for(let m=0;m<bit;m++){const z=bit+m;one[z]=one[m]|word;two[z]=two[m]|(one[m]&word);three[z]=three[m]|(two[m]&word);
 const size=pop[z],special=pop[z&3],required=161-37*size+3*size*(size-1)+(size-2)*special-(special===2?9:0);
 if(required>score(size,pop[three[z]])+score(n-size,9-pop[one[z]]))return false;
 }return true;}
 function minimumEdge(mask){for(let x=0;x<9;x++)if(mask>>x&1)for(let y=0;y<x;y++)if(!(mask>>y&1)&&points.every(w=>((w>>x^w>>y)&1)===0))return false;return true;}
 function finish(){const original=points.length;let valid=true;for(let c=0;c<9&&valid;c++)for(let t=0;t<cap[c];t++){points.push(1<<c);if(!hereditary(points.length-1)){valid=false;break;}}
 if(valid){if(points.length!==13)throw Error("insufficient regular nodes");stats.finished++;
 const holes=base.map(h=>vtx.reduce((m,i)=>m|((points[i]>>h&1)<<i),0));if(new Set(holes).size===9){stats.admissible++;examples.push(points.slice());}}points.length=original;}
 function choose(left,start){stats.edgeStates++;if(!left){finish();return;}if(cap.reduce((s,x)=>s+Math.min(left,x),0)<2*left)return;
 for(let z=start;z<edges.length;z++){const w=edges[z],lo=31-Math.clz32(w&-w),hi=31-Math.clz32(w^(w&-w));if(!cap[lo]||!cap[hi]||!minimumEdge(w))continue;points.push(w);
 if(hereditary(points.length-1)){cap[lo]--;cap[hi]--;choose(left-1,z);cap[lo]++;cap[hi]++;}points.pop();}
 }
 if(hereditary(0)&&hereditary(1))choose(k,0);return {a,b,intersection,stats,examples};
}
module.exports={signedIncidences};

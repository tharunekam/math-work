function signedTen(a,b,intersection){
 const n=13,base=Array.from({length:10},(_,i)=>i),vtx=Array.from({length:13},(_,i)=>i),pop=new Uint8Array(8192);for(let m=1;m<8192;m++)pop[m]=(m&1)+pop[m>>1];
 const A=(1<<a)-1,B=(1<<intersection)-1|((1<<(b-intersection))-1)<<a,edges=[];for(let m=0;m<1024;m++)if(pop[m]===2)edges.push(m);
 const points=[A,B],cap=base.map(i=>3-(A>>i&1)-(B>>i&1)),n3=8-a-b,stats={edgeStates:0,finished:0,admissible:0},examples=[];
 const score=(n,h)=>{let e;switch(n){case 0:case 1:case 2:e=0;break;case 3:e=h?0:1;break;case 4:e=3;break;case 5:e=7;break;case 6:e=14;break;case 7:e=h?23:22;break;case 8:e=Math.min(36,34+h);break;case 9:e=Math.min(54,48+2*h);break;case 10:e=[66,68,70,72,74,73,75][Math.min(6,h)];break;case 11:e=[89,92,94,96,98,100,100,101,101,102][Math.min(9,h)];break;case 12:e=[120,122,123,126,127,128,130,131,132,132,134,134,136][Math.min(12,h)];break;case 13:e=170;break;}return e-h;};
 const triples=[];for(let m=0;m<1024;m++)if(pop[m]===3)triples.push(m);
 const four=Array.from({length:13},()=>Array.from({length:13},()=>Array(13).fill(false)));
 const q=(v,w)=>v<2&&w<2?-1:v<2||w<2?7:6;
 function tripleOK(n){for(let u=0;u<n;u++)for(let v=0;v<u;v++){
 const vs=[v,u,n],ws=vs.map(i=>points[i]),hh=pop[ws[0]&ws[1]&ws[2]];if(hh>1)return false;
 const sum=q(v,u)+q(u,n)+q(v,n),co=sum+pop[ws[0]&ws[1]]+pop[ws[1]&ws[2]]+pop[ws[0]&ws[2]],rf=161-vs.reduce((a,v)=>a+37+(v<2?1:0),0)+sum;
 const h=10-pop[ws[0]|ws[1]|ws[2]],options=(hh?[-1]:[0,1]).filter(w=>rf-w<=score(10,h)&&(w!==1||co<=23)).filter(w=>vs.every((s,k)=>{const i=vs[(k+1)%3],j=vs[(k+2)%3],remaining=10-pop[points[i]|points[j]],hv=pop[points[s]&~(points[i]|points[j])],deg=37+(s<2?1:0)-q(i,s)-q(j,s)+w;
 return (i<2&&j<2)||remaining!==3||(deg-hv>=24&&(hv!==0||deg>=25));}));
 if(!options.length)return false;four[v][u][n]=options.length===1&&options[0]===1;
 if(four[v][u][n])for(let a=0;a<v;a++)if(four[a][v][n]&&four[a][u][n]&&four[a][v][u])return false;
 }return true;}
 const recorded={"72/3":[[1,9,0,0,0,0,0,0,0,0,0],[3,5,2,0,0,0,0,0,0,0,0],[3,5,2,0,0,0,0,0,0,0,0],[2,7,1,0,0,0,0,0,0,0,0]],"74/4":[[0,8,2,0,0,0,0,0,0,0,0],[0,8,2,0,0,0,0,0,0,0,0]],"75/6":[[0,6,0,4,0,0,0,0,0,0,0],[0,6,0,4,0,0,0,0,0,0,0],[0,6,0,4,0,0,0,0,0,0,0]],"75/7":[]};
 function catalogue(v){for(let z=0;z<=v;z++)for(let y=0;y<z;y++)for(let x=0;x<y;x++){
 const tri=[x,y,z],a=points[x],b=points[y],c=points[z],union=a|b|c,hh=pop[a&b&c],hr=10-pop[union];if(hh>1)return false;
 const sig=161-111-(x<2)-(y<2)-(z<2)+q(x,y)+q(x,z)+q(y,z),cs=q(x,y)+q(x,z)+q(y,z)+pop[a&b]+pop[a&c]+pop[b&c];let allowed=false;
 for(const w of hh?[-1]:[0,1]){const fs=sig-w,E=fs+hr;if(fs>score(10,hr)||w===1&&cs>23)continue;const shapes=recorded[E+"/"+hr];if(!shapes){allowed=true;break;}const hist=Array(11).fill(0);for(let i=0;i<=v;i++)if(i!==x&&i!==y&&i!==z)hist[pop[points[i]&~union]]++;if(shapes.some(row=>hist.every((n,i)=>n<=row[i]))){allowed=true;break;}}
 if(!allowed)return false;
 }return true;}
 const one=new Uint16Array(8192),two=new Uint16Array(8192),three=new Uint16Array(8192);
 function hereditary(v){const word=points[v],bit=1<<v;for(let m=0;m<bit;m++){const z=bit+m;one[z]=one[m]|word;two[z]=two[m]|(one[m]&word);three[z]=three[m]|(two[m]&word);
 const size=pop[z],special=pop[z&3],required=161-37*size+3*size*(size-1)+(size-2)*special-(special===2?9:0);
 if(required>score(size,pop[three[z]])+score(n-size,10-pop[one[z]]))return false;
 }return true;}
 function minimumEdge(mask){for(let x=0;x<10;x++)if(mask>>x&1)for(let y=0;y<x;y++)if(!(mask>>y&1)&&points.every(w=>((w>>x^w>>y)&1)===0))return false;return true;}
 function choose(threes,twos,start){stats.edgeStates++;
 if(threes+twos===0){if(cap.some(c=>c!==0))return;stats.finished++;const h=base.map(j=>vtx.reduce((t,i)=>t|((points[i]>>j&1)<<i),0));if(new Set(h).size===10){if(stats.admissible<400)examples.push(points.slice());stats.admissible++;}return;}
 if(cap.some(c=>c>threes+twos))return;
 const list=threes?triples:edges;
 for(let z=start;z<list.length;z++){const w=list[z],digits=base.filter(k=>w>>k&1);if(digits.some(i=>!cap[i])||!minimumEdge(w))continue;points.push(w);
 const v=points.length-1;if(tripleOK(v)&&hereditary(v)&&catalogue(v)){for(const i of digits)cap[i]--;if(threes)choose(threes-1,twos,threes===1?0:z);else choose(0,twos-1,z);for(const i of digits)cap[i]++;}
 points.pop();}
 }
 if(hereditary(0)&&hereditary(1))choose(n3,11-n3,0);return {a,b,intersection,stats,examples};
}
module.exports={signedTen};

'use strict';
/* Necessary sign conditions for a uniform, affinely represented rank-three chirotope. */
const templates=new Map();
function system(n,D,L){
 const N=n*n*n+3,known=1,par=new Int32Array(N),flip=new Uint8Array(N);for(let i=0;i<N;i++)par[i]=i;
 let changed=false;
 function root(i){if(par[i]!==i){const j=par[i];par[i]=root(j);flip[i]^=flip[j];}return par[i];}
 function diff(x,y){const i=Math.abs(x),j=Math.abs(y);if(root(i)!==root(j))return -1;return flip[i]^flip[j]^Number(x<0)^Number(y<0);}
 function join(x,y,k){const i=Math.abs(x),j=Math.abs(y),a=root(i),b=root(j),v=flip[i]^flip[j]^Number(x<0)^Number(y<0)^k;if(a===b)return !v;par[a]=b;flip[a]=v;changed=true;return true;}
 function ord(a,b,c){let v=1;if(a>b){[a,b]=[b,a];v=-v;}if(b>c){[b,c]=[c,b];v=-v;}if(a>b){[a,b]=[b,a];v=-v;}return v*(2+(a*n+b)*n+c);}
 const di=new Set(D.map(([a,b])=>(1<<a)|(1<<b))),all=[...D,...L];for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++){const [a,b]=all[i],[c,d]=all[j];if(a===c||a===d||b===c||b===d)continue;
  if(j>=D.length&&[a,b].some(x=>[c,d].some(y=>di.has((1<<x)|(1<<y)))))continue;
  if(!join(ord(a,b,c),ord(a,b,d),1)||!join(ord(c,d,a),ord(c,d,b),1))return {check:()=>false};
 }
 const initialP=par.slice(),initialF=flip.slice(),[circuit,grass]=templates.get(n)||[[],[]];
 if(!templates.has(n)){
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  circuit.push([ord(b,c,d),-ord(a,c,d),ord(a,b,d),-ord(a,b,c)]);
  for(let i=0;i<n;i++)if(i!==a&&i!==b&&i!==c&&i!==d)grass.push([ord(i,a,b),ord(i,c,d),-ord(i,a,c),ord(i,b,d),ord(i,a,d),ord(i,b,c)]);
 }
 templates.set(n,[circuit,grass]);}
 function check(signs){par.set(initialP);flip.set(initialF);for(const [k,v]of signs)if(!join(k+2,known,v))return false;
  do{changed=false;for(const c of circuit){for(let h=0;h<4;h++){const a=c[(h+1)%4],b=c[(h+2)%4],d=c[(h+3)%4];if(diff(a,b)===0&&diff(a,d)===0&&!join(c[h],a,1))return false;}}
   for(const g of grass){const a=diff(g[0],g[1]),b=diff(g[2],g[3]),c=diff(g[4],g[5]);
    if(a>=0&&a===b&&!join(g[4],g[5],1-a))return false;
    if(b>=0&&b===c&&!join(g[0],g[1],1-b))return false;
    if(c>=0&&c===a&&!join(g[2],g[3],1-c))return false;}
  }while(changed);return true;
 }return {check};
}
module.exports={system};

import {phaseGraph} from '../exact-stars.mjs';
export function thirtyCore(){
 const G=phaseGraph(30),charts=[],mod=k=>(k%30+30)%30;
 const triangleFree=S=>{const e=G.edges(S);for(let i=0;i<S.length;i++)for(const j of e[i])for(const k of e[j])if(k!==i&&e[i].includes(k))return false;return true;};
 for(let b=1;b<=4;b++)for(let c=b+1;c<=4;c++){
 const rays=[0,b,c],S=[G.z,...rays.map(k=>G.w[k])],root=G.valid(S)&&triangleFree(S);
 const tips=rays.map(k=>{let t=[];if(!root)return t;for(let e=-4;e<=4;e++)if(e){const Y=G.minus(G.w[k],G.w[mod(k+e)]);if(S.some(t=>G.key(t)===G.key(Y)))continue;
 if(G.valid([...S,Y])&&triangleFree([...S,Y]))t.push({e,Y});}return t;});
 let tested=0,accepted=[];for(const x of tips[0])for(const y of tips[1])for(const z of tips[2]){
 const selected=[x,y,z],v=[...new Map(selected.map(t=>[G.key(t.Y),t.Y])).values()];tested++;
 if(G.valid([...S,...v])&&triangleFree([...S,...v]))accepted.push(selected.map(t=>t.e));}
 charts.push({rays,root,options:tips.map(a=>a.map(t=>t.e)),tested,accepted});}return charts;
}
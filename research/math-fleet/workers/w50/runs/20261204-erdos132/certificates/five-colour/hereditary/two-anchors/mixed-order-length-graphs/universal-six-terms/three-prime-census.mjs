import {phaseGraph} from '../exact-stars.mjs';
import {prime3Strict} from './three-prime-field81.mjs';
export function receipt(){const strict=prime3Strict(),G=phaseGraph(30),{z,w,plus,minus,key,get,edges}=G,ok=S=>S.every((x,i)=>S.slice(0,i).every(y=>{const g=get(minus(x,y));return g.norm===1&&!g.long;})),grid=[];
 for(let a=1;a<5;a++){const S=[z,w[0],w[5],w[a]],candidates=[];for(let j=0;j<30;j++){const y=plus(w[a],w[j]);if(S.some(q=>key(q)===key(y)))continue;if(ok([...S,y]))candidates.push(j);}grid.push({a,candidates,oldEdges:edges(S)[3]});}
 const K=phaseGraph(24),v=K.minus(K.minus(K.w[1],K.w[2]),K.w[0]);return {strict,grid,order24relative:K.get(v),testedResidueTriples:79*78/2,orientedGridDirections:120};}

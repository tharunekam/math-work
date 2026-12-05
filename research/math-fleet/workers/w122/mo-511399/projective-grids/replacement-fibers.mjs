import {verify} from './nine-unrestricted-fibers.mjs';
const models=[[1,28440881,50555242668840],[1,97,17480760],[1,161,1680],[1,8,161],[1,3,17],[1,721,32760],[1,5617,1974024]];
const expected=[['1','609960','20720703'],['1','5','26'],['1','3','17','120'],['1','3','19','120'],['1','161','1680'],['1','15','528'],['1','120','4095']];
let pairs=0;
for(let i=0;i<models.length;i++){
  const result=verify(models[i]);
  pairs+=result.orbit_pairs;
  if(String(result.marks)!==String(expected[i]))throw Error('Unexpected mark set');
  console.log(JSON.stringify(result));
}
if(pairs!==96883)throw Error('Incomplete orbit coverage');

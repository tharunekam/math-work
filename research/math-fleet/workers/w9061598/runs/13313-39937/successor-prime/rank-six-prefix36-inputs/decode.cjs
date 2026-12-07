"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
function readRows(){const read=x=>JSON.parse(fs.readFileSync(path.join(__dirname,x),"utf8"));
const dictionary=read("dictionary.json"),states=[];for(const name of fs.readdirSync(__dirname).filter(x=>/^rows-\d+\.json$/.test(x)).sort())for(const [keep,...added]of read(name)){const old=states.at(-1)||[];assert.ok(keep>=0&&keep<=old.length);for(const i of added)assert.ok(Number.isInteger(i)&&i>=0&&i<dictionary.length);states.push([...old.slice(0,keep),...added.map(i=>dictionary[i])]);}
const prior=read("../rank-six-named36.json");for(const[k,h]of Object.entries(prior.boundarySha256)){const rows=states.filter(x=>x.length===Number(k));assert.equal(rows.length,prior.boundaries[k]);assert.equal(crypto.createHash("sha256").update(JSON.stringify(rows)).digest("hex"),h)}return states;}
module.exports={readRows};if(require.main===module)console.log(readRows().length,"authenticated finite forest prefixes");

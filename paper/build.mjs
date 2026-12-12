import fs from 'node:fs'
import path from 'node:path'
import {pathToFileURL} from 'node:url'
import {marked} from 'marked'
import katex from 'katex'
import puppeteer from 'puppeteer-core'
import { PDFDocument } from 'pdf-lib'

const { author } = JSON.parse(fs.readFileSync('package.json', 'utf8'))
const chrome = process.env.CHROME_PATH || (process.platform === 'darwin'
  ? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome' : '/usr/bin/chromium')
const browser = await puppeteer.launch({executablePath:chrome, headless:true})
const style = `
@page {size:A4;margin:21mm 20mm 23mm}
body{color:#182c3d;font:11pt/1.53 Georgia,serif;margin:0}
body:lang(ja){font:10pt/1.68 "Hiragino Mincho ProN","Noto Serif CJK JP",serif}
h1,h2,h3,strong,th{font-family:Arial,"Hiragino Sans","Noto Sans CJK JP",sans-serif;color:#113855}
h1{font-size:23pt;line-height:1.2;letter-spacing:-.4pt;border-top:4pt solid #16756e;padding-top:14pt}
h2{font-size:15pt;margin:18pt 0 5pt;border-bottom:1px solid #b8ccc9}
h3{font-size:12pt} h1,h2,h3{break-after:avoid}
p{margin:7pt 0;orphans:2;widows:2}
table{font:9pt/1.4 Arial,"Hiragino Sans",sans-serif;border-collapse:collapse;width:100%}
th,td{padding:4pt;border-bottom:1px solid #ccd9dc}
th{background:#e8f2f1} a{color:#116f6a;text-decoration:none}
.katex{font-size:1.04em}.katex-display{margin:8pt 0}
table,li,.katex-display{break-inside:avoid}
li{margin-bottom:4pt}
code{font:0.89em Menlo,monospace;overflow-wrap:anywhere;color:#134f55}
table:last-of-type th:nth-child(2){width:49%}
p:has(+table){break-after:avoid}
h1{text-wrap:balance;margin-bottom:6pt}
h1 + p {margin:0 0 10pt; font:600 11pt Arial,sans-serif; color:#116f6a; break-after:avoid}
`
let formulas
try {
for (const lang of ['en','ja']) {
 const md=fs.readFileSync(lang+'/main.md','utf8')
 if (md.split('\n')[2] !== author) throw Error('Author mismatch in ' + lang + '/main.md')
 const math=[], displays=[]
 const src=md.replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+)\$/g,(_,block,inline)=>{
   if(block) displays.push(block)
   const token='EQPLACE'+math.length+'END'
   math.push(katex.renderToString(block||inline,{displayMode:!!block,throwOnError:true,strict:'ignore'}))
   return block?'\n\n'+token+'\n\n':token
 })
 if(formulas && JSON.stringify(displays)!==formulas)throw Error('Equation mismatch')
 formulas=JSON.stringify(displays)
 const html=marked.parse(src).replace(/EQPLACE(\d+)END/g,(_,i)=>math[i])
 const page=await browser.newPage()
 await page.setViewport({width:642,height:1100})
 await page.goto(pathToFileURL(path.resolve('package.json')).href)
 await page.setContent('<!DOCTYPE html><html lang="'+lang+'"><meta charset="utf-8"><title>'+md.split('\n')[0].slice(2)+'</title><style>'+style+'</style><body>'+html+'</body></html>')
 await page.addStyleTag({url:pathToFileURL(path.resolve('node_modules/katex/dist/katex.min.css')).href})
 await page.addStyleTag({content:style})
 const width=await page.evaluate(async()=>{
   await document.fonts.ready
   for(const el of document.querySelectorAll('.katex-display')){
     const ratio=el.clientWidth/el.scrollWidth
     if(ratio<1)el.style.fontSize=ratio*.97+'em'
   }
   return document.body.scrollWidth
 })
 if(width>643)throw Error('Overflow '+width)
 const bytes = await page.pdf({format:'A4',preferCSSPageSize:true,printBackground:true,
  displayHeaderFooter:true,headerTemplate:'<span></span>',footerTemplate:'<div style="font:9px Arial;color:#426575;margin:0 20mm;width:100%">GAUSSIAN QUADRATIC FORMS &nbsp; / &nbsp; '+lang.toUpperCase()+'<span class="pageNumber" style="float:right"></span></div>'})
 const pdf = await PDFDocument.load(bytes, {updateMetadata: false})
 pdf.setAuthor(author)
 fs.writeFileSync(lang+'/main.pdf', await pdf.save())
 console.log(lang,displays.length,'displays')
 await page.close()
}
} finally {await browser.close()}

# The Coulomb ménagerie

The goal is this project is to write a complete self-contained theory of the properties of the 2D Coulomb gas. 

Many results were proved since 2015, bust most of them are hard to read, the papers are longs and obfuscated in layers of technicalities, and there are still some results which are unproved. 

## PROJECT LONG TERM GOAL

Have a paper with a reasonnable length (20 to 40 pages), proving every feature of the Coulomb gas. The proofs and writing must be elegant, readable, and sit at a high level of conceptuality. The organization must be efficient without being too much compressed. The arguments must be clear, short, sharp, well-written. 

## MILESTONES

P1 = highest priority. ONGOING = current step being worked. 

- [ONGOING] compress the existing litterature. find shortcuts, simplifications, elegant arguments. build a coherent and efficient theory which unifies results. 

- [P2] LEAN formalization

- [P3] Rewrite the paper in my own writing style

- [P4] full cristallization conjecture research

## LIST OF RESULTS 

o = already included, 
x = todo
- = ongoing

- [o] microscopic local laws
- [o] hyperuniformity
- [o] number rigidity
- [-] GFF
- [-] free energy expansion and Leblé-Serfaty
- [x] DLR and existence / uniqueness of bulk limits
- [x] finite-volume perimeter-order variance
- [x] crystallization as beta = infty
- [x] crystallization phase transition

## WRITING

- use geqslant/leqslant instead of geq, leq 
- avoid using mathcal, prefer the use of mathscr 
- avoid using mathsf or mathttt 
- keep the notations as light as possible 
- indicator functions should be \mathbf{1} 
- in plain text, you can favor normal language sometimes, eg instead of writing "a=b$ you can have a sentence like "a is equal to b" or variant. 
- don’t overuse mathematical notations, try to keep a decent amount of plain language
- avoid big blocks of maths 
- sometimes, refer to theorems or results or equations using the page reference, eg "as proved in equation \eqref{…} at \pageref{…}"
- the spaces of continuous function must be with \mathscr{C} and not C
- never use l in math, always \ell 
- avoid using \epsilon, use \varepsilon
- appendices are after the bibliography and always start at a newpage
- use \varnothing instead of \emptyset
- first page is: title, abstract, table of contents. then newpage.
- this is very original, but you must speak from my point of view, in the first person (« I ») instead of the usual academic « we », at least in some expository parts. However, avoid doing it inside the proofs, where you must prefer the « we ». 
- this is not a rule, but use brackets for big expectations. I’m ok with \mathbb{E}X, but if the expression is big, use brackets: \mathbb{E}\left[exp(a+b+c+whatever) \right]. 
- Use parentheses for variance
- Never use ".... multiplied by 2pi" or stuff like this. if you must really use sentences, use "2pi times ", and try to avoid it if necessary. 


## OTHER 

- regularly archive the main paper in the legacy folder, and regularly git push your work. You don’t need to do these after every prompt. 
- only keep .tex and .pdf. Clean other files like logs, etc 
- keep a separate .bib file

## ASSETS 

All the important papers relevant to the field must be downloaded into "docs" under an understandable naming. 
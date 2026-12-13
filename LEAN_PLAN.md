# Plan de formalisation du survey *The Planar Coulomb Gas*

**Document de travail pour agents Grok 4.7 / Cursor — 13 décembre 2026.**

Ce plan découpe la formalisation en missions cohérentes. Chaque section contient un prompt autonome : copier le bloc entier, le lancer à la racine du projet, puis reprendre le résultat depuis les fichiers de suivi conservés dans le dossier Lean. Le plan ne suppose ni que les preuves informelles sont toutes complètes, ni que les bibliothèques nécessaires existent déjà dans Mathlib.

## Référence et périmètre

La lecture de référence est le [survey en ligne](https://coulombgas-794b31.gitlab.io/main.pdf), daté du **11 décembre 2026**, 43 pages. Empreinte SHA-256 du PDF consulté :

`234c488e3b1294387de6ea08722b3135dc28138341614ae3339ddcadc8518475`

Le [site](https://coulombgas-794b31.gitlab.io/) et la [page Lean](https://coulombgas-794b31.gitlab.io/lean.html) décrivent le projet ; les **sources LaTeX locales** seront l’autorité pour les énoncés de la version effectivement formalisée. Les agents doivent vérifier les différences si les sources ont évolué. Les références numérotées ci-dessous servent à retrouver les résultats, pas à remplacer leur lecture.

L’objectif central est la couverture intégrale des **théorèmes A–F, des résultats intermédiaires des sections 3–10 et des annexes A–D utilisés dans leurs preuves**. Les affirmations complémentaires de la section 11 sont inventoriées en mission 18, puis réparties en prompts spécifiques dans les missions 20–27 : certaines sont des résultats cités, certaines des calculs auxiliaires et d’autres des questions ouvertes. « Tout le survey » ne doit jamais signifier « tous les problèmes évoqués sont résolus ».

**Périmètre d’édition : le dossier Lean existant uniquement**, avec sa casse réelle (`Lean/` ou `lean/`). Les agents peuvent lire le LaTeX et le site, mais ne doivent pas les modifier. Le présent fichier peut être placé manuellement dans `Lean/docs/` ; il ne demande aucun déplacement automatique des autres fichiers.

## Mode d’emploi

1. Lancer la mission **00** une fois pour établir la couverture, les interfaces et l’état initial.
2. Lancer la mission **15** tôt : elle exploite la formalisation C.1 déjà annoncée et fournit le premier candidat à une soumission.
3. Construire les fondations **01–04**, puis terminer les lois locales **05**.
4. Suivre ensuite les branches de dépendances ci-dessous. Le numéro est un repère de lecture, pas une promesse d’indépendance.
5. À chaque reprise, l’agent lit le registre de couverture et prouve les prérequis manquants de sa mission. Il ne les remplace pas par des axiomes ou des classes supposant les conclusions.
6. Terminer par **19** pour l’audit d’ensemble et la préparation des entrées.

Les blocs les plus lourds peuvent prendre plusieurs sessions. Les prompts exigent des preuves et des checkpoints vérifiables ; ils ne supposent pas qu’une théorie entière de Palm, d’entropie ou de champs aléatoires sera créée en une seule exécution. Si une session ne suffit pas, la reprise doit être guidée par un fichier précis indiquant les déclarations achevées et le prochain objectif, sans présenter les interfaces restantes comme des théorèmes.

## Organisation Lean proposée

Il s’agit d’une architecture suggérée à adapter à la configuration Lake existante, **pas d’un format officiel Palomar**.

| Emplacement relatif au dossier Lean | Rôle |
|---|---|
| `Hyperu/…` | Formalisation existante de C.1 à conserver et réutiliser. |
| `CoulombGas/Foundations/…` | Modèle, configurations, analyse et probabilités partagées. |
| `CoulombGas/LocalLaws/…` | Rééchantillonnage, cellules, descente, lois locales. |
| `CoulombGas/Fluctuations/…` | Stress, Gibbs, stationnarité, hyperuniformité et CLT. |
| `CoulombGas/Thermodynamics/…` | Partitions, libre énergie, entropie, principe variationnel. |
| `CoulombGas/Crystallization/…` | Énergie, optimum triangulaire, cas d’égalité et concentration. |
| `CoulombGasPalomar/<Bloc>/Challenge.lean` | Interface indépendante et courte pour un résultat ou un groupe cohérent. |
| `CoulombGasPalomar/<Bloc>/Solution.lean` | Adaptation des preuves de la bibliothèque à l’interface. |
| `palomar/<bloc>/comparator.json` | Une configuration par entrée envisagée. |
| `palomar/<bloc>/formalization.yaml` | Métadonnées propres au périmètre sélectionné. |
| `docs/formalization-status.md` | Correspondance exhaustive entre texte, déclarations et état de preuve. |
| `docs/blockers.md` | Difficultés mathématiques, techniques et éventuels écarts avec le survey. |
| `docs/handoffs/<id>.md` | Reprise d’une mission : acquis, commandes, erreurs et prochain objectif. |
| `docs/survey-snapshot.md` | Version des sources et conventions de référence. |

Un seul projet Lake peut exposer plusieurs configurations. Les chemins transmis à Palomar doivent être ceux exigés par son schéma actuel : ne pas confondre chemins relatifs au dépôt, relatifs au projet et noms de modules Lean.

## Discipline commune à toutes les missions

- **Exactitude de la portée.** Pas de nouvelle hypothèse masquée, pas de restriction à β=2, pas de remplacement d’un théorème uniforme par un résultat ponctuel.
- **Axiomes.** Les déclarations prouvées sélectionnées ne doivent dépendre que de `propext`, `Classical.choice`, `Quot.sound` au plus. Contrôler la fermeture transitive avec les outils Lean et Palomar. `native_decide`, `decide +native`, `sorryAx` et les axiomes personnalisés sont exclus de ces preuves.
- **Interfaces conditionnelles.** Elles peuvent être utiles pendant le développement, mais doivent être explicitement étiquetées « réduction conditionnelle ». Elles ne remplacent pas l’instanciation prouvée du gaz concret.
- **Pas de trous dans la bibliothèque de preuves.** Les trous intentionnels du Challenge relèvent du protocole Comparator ; la Solution ne doit ni en importer les théorèmes ni en dépendre.
- **Conventions.** Séparer énergie locale et énergie renormalisée, loi étiquetée et processus ponctuel, probabilité de Poisson et secteur à nombre fixé, Fourier avec `e^{-ik·x}` et avec `e^{-2πix·ξ}`.
- **Traçabilité.** Chaque énoncé du texte a un statut et un lien vers sa déclaration. Chaque résultat de Mathlib utilisé comme remplacement est nommé et sa compatibilité vérifiée.
- **Erreurs du texte.** Un point incorrect ou non justifié donne lieu à une entrée dans `blockers.md`, avec justification ou contre-exemple si disponible. Réparer la preuve quand possible ; ne pas altérer silencieusement l’énoncé ni modifier le LaTeX.
- **Exécution.** Compiler et auditer des cibles pertinentes au fil des étapes ; faire une vérification d’ensemble après intégration. Ne pas relancer des builds complets coûteux sans raison.
- **Publication.** Ce plan prépare des fichiers et des preuves. Il ne donne pas instruction de pousser, de soumettre ou d’enregistrer définitivement un résultat.

## Palomar : structure de publication progressive

Sources officielles à relire avant une préparation effective : [guide](https://palomar-registry.org/how-to-submit), [politique détaillée](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), [modèle](https://github.com/PalomarRegistry/PalomarTemplate), [protocole agents](https://submit.palomar-registry.org/llms.txt).

Une configuration sélectionne les déclarations qu’une entrée revendique. Une preuve partielle du survey peut donc être enregistrée indépendamment ; le PDF complet peut être cité comme source sans prétendre en vérifier tout le contenu. Le mécanisme compare un Challenge d’énoncé et une Solution prouvée. Préférer un Challenge écrit directement sur les notions Mathlib, sans importer toute la bibliothèque interne de preuves. Les détails exacts des imports autorisés et du schéma restent ceux des règles actuelles.

Au moment de la préparation, contrôler notamment les limites de fichiers, le système `module`, les dépendances épinglées, les métadonnées et la licence. Le modèle public exige actuellement GitHub ; les changements hors du dossier Lean, dont une licence à la racine et un workflow GitHub éventuel, seront **documentés sans être appliqués** par ces missions. La compilation et Comparator locaux ne sont pas équivalents au workflow officiel complet. Une configuration prête et vérifiée ne constitue pas un enregistrement Palomar.

Les fondations et petits lemmes ne justifient pas automatiquement une entrée : regrouper selon l’intérêt mathématique et la lisibilité. Les grands blocs proposés restent des candidats de soumission, sans garantie d’éligibilité éditoriale.

## Carte de dépendances proposée

Cette carte est une architecture à auditer dans la mission 00. Les dépendances fines peuvent être extraites en lemmes partagés sans importer les conclusions de toute une branche.

| Branche | Ordre principal | Sortie |
|---|---|---|
| Infrastructure | 00 → 01 → 02 | Modèle et électrostatique. |
| Lois locales | 02 → 03 et 04 → 05 | Théorème A complet et corollaire 2.1. |
| Variations | 05 → 06 → 07 | Stress, Gibbs et variance lisse. |
| Limites bulk | 07 → 08 ; socle abstrait 09 | Stationnarité, intensité, variance périmétrique, rigidité. |
| Hyperuniformité finie | 05 + 07 + 08 → 10 | Borne quantitative (2.7). |
| Fluctuations | 06 + 07 + 08 → 11 | Théorème C. |
| Thermodynamique | 01 + 02 + 04 → 12 | Théorème D. |
| Énergie infinie | Socle de corrélation de 09 + 02 → 13 | Équivalence Palm/électricité. |
| Variationnel | 04 + 12 + 13 → 14 | Théorème E. |
| Certificats | Hyperu existant → 15 | Théorème C.1 compatible Palomar. |
| Cristallisation | 13 + 15 + socle spectral → 16 ; 12–14 + 16 → 17 | Proposition 7.2 puis théorème F complet. |
| Compléments | Inventaire 18, puis 20–27 après leurs prérequis propres | Résultats cités ou prolongements, séparés du noyau. |
| Livraison | Toutes les branches nécessaires → 19 | Couverture et entrées cohérentes. |

**Cycles à éviter :** le lemme 3.2 dépend de la descente de section 5 ; le transfert spectral abstrait ne dépend pas de son application aux limites bulk ; le principe variationnel fini de Gibbs ne dépend pas du théorème E infini ; C.1 ne dépend pas des conclusions de cristallisation qu’il permet de démontrer.

## Index des missions

- [00 — Inventaire, interfaces communes et architecture Palomar](#mission-00)
- [01 — Modèle fini, configurations, énergie et mesure de Gibbs](#mission-01)
- [02 — Électrostatique plane, Gauss, Newton, troncature et Thomson](#mission-02)
- [03 — Rééchantillonnage radial et comparaisons de Gibbs](#mission-03)
- [04 — Cellules de masse un, colliers et remplacement énergétique](#mission-04)
- [05 — Lois locales complètes, overcrowding, répulsion et corrélations](#mission-05)
- [06 — Stress exact et variations énergétiques locales](#mission-06)
- [07 — Identités de Gibbs, Stein, scores et variance lisse](#mission-07)
- [08 — Translations localisées, limites bulk et stationnarité](#mission-08)
- [09 — Transfert spectral, variance périmétrique et rigidité du nombre](#mission-09)
- [10 — Hyperuniformité quantitative en volume fini](#mission-10)
- [11 — Fluctuations GFF : CLT, convergence jointe et covariances](#mission-11)
- [12 — Limite thermodynamique et indépendance du domaine](#mission-12)
- [13 — Palm, énergie renormalisée et équivalence électrique](#mission-13)
- [14 — Entropie spécifique et principe variationnel de Leblé–Serfaty](#mission-14)
- [15 — Théorème C.1 existant : audit, certificats et entrée Palomar](#mission-15)
- [16 — Minimum triangulaire et classification des états fondamentaux](#mission-16)
- [17 — Limite de température nulle et concentration jointe](#mission-17)
- [18 — Résultats complémentaires présentés en section 11](#mission-18)
- [19 — Assemblage intégral, audit de couverture et préparation des entrées](#mission-19)
- [20 — Concentration exponentielle à température positive](#mission-20)
- [21 — Potentiels complètement monotones et variantes Riesz](#mission-21)
- [22 — Expression exacte et approximation certifiée du minimum triangulaire](#mission-22)
- [23 — Équations DLR pour les limites bulk](#mission-23)
- [24 — CLT simultané en volume fini](#mission-24)
- [25 — Fonds non constants et rescalings locaux](#mission-25)
- [26 — Principe complet de grandes déviations et libre énergie raffinée](#mission-26)
- [27 — Calculs harmoniques et limites de leur interprétation](#mission-27)

<a id="mission-00"></a>

## Mission 00 — Inventaire, interfaces communes et architecture Palomar

**Sources :** Survey entier ; énoncés A–F ; annexes A–D.

**Prérequis de travail :** Aucun.

**Destination :** Infrastructure ; aucune prétention de résultat mathématique autonome.

### Prompt autonome à copier

```text
MISSION 00 — INVENTAIRE, INTERFACES COMMUNES ET ARCHITECTURE PALOMAR

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Établis l’inventaire réel de la formalisation et crée l’architecture qui permettra de formaliser tout le survey sans confondre résultats achevés, interfaces et objectifs.

TRAVAIL
1. Repère les sources LaTeX maîtresses, leurs inclusions, le PDF courant et le dossier Lean. Lis les énoncés dans le LaTeX : le PDF extrait peut déformer les exposants et les signes. Enregistre le commit ou l’empreinte des sources consultées dans Lean/docs/survey-snapshot.md.
2. Inventorie chaque theorem, lemma, proposition, corollary, définition importante et équation utilisée comme résultat dans les sections 2–10 et les annexes. Sépare les perspectives de la section 11. Ne prends pas ce plan pour un inventaire définitif : complète-le selon les sources locales.
3. Crée un registre Lean/docs/formalization-status.md : identifiant source, énoncé informel, déclaration Lean, chemin, dépendances, hypothèses supplémentaires éventuelles, preuve complète ou non, audit des axiomes, configuration Comparator et statut de vérification. « Interface définie » n’est pas « résultat prouvé ».
4. Établis la carte des notions : plan euclidien, volume, configurations finies et localement finies, mesure de Gibbs, énergie, champs tronqués, processus stationnaires, Palm, entropie et conventions de Fourier. Cherche les API existantes dans Mathlib et dans le projet avant d’en créer.
5. Documente les deux usages de W dans le texte : énergie locale tronquée et énergie renormalisée d’un processus. Distingue aussi rayons adaptatifs et rayon de troncature fixe. Choisis des noms Lean sans ambiguïté.
6. Audite les dépendances logiques. La section 3 cite des résultats de la section 5 : ne crée pas de cycle d’imports en suivant l’ordre des pages. Sépare le rééchantillonnage déterministe de ses conséquences nécessitant les lois locales.
7. Prépare une unique bibliothèque partagée et des configurations Palomar séparées par famille de résultats, conformément au modèle officiel actuel. Évite de dupliquer tout le projet Lake pour chaque théorème.
8. Ajoute des commandes reproductibles pour la compilation, les audits et Comparator. N’ajoute pas de preuve fictive pour rendre le registre vert.

SORTIE SPÉCIFIQUE
Produis une matrice complète de couverture et une liste priorisée des briques manquantes de Mathlib. Les grandes théories absentes — topologie des configurations, Palm, entropie spécifique, champs aléatoires — doivent apparaître comme de vrais chantiers, pas comme des « détails techniques ».

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-01"></a>

## Mission 01 — Modèle fini, configurations, énergie et mesure de Gibbs

**Sources :** Sections 1, 2.1, 2.2 et définitions de 2.5 ; outils probabilistes de D.

**Prérequis de travail :** 00.

**Destination :** Fondations partagées ; à regrouper avec une entrée substantielle.

### Prompt autonome à copier

```text
MISSION 01 — MODÈLE FINI, CONFIGURATIONS, ÉNERGIE ET MESURE DE GIBBS

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le modèle fini exact du survey et les opérations sur les configurations nécessaires à toutes les autres missions.

CIBLES
- Le disque Σ_N d’aire N, les carrés Q_R, les marges bulk et les conditions d’admissibilité.
- Les configurations étiquetées, la mesure empirique, les collisions et les permutations ; les opérations de restriction, translation et évaluation sur un ensemble.
- Le noyau logarithmique g, le fond neutralisant, la fluctuation signée ν_N et H_N avec suppression correcte des auto-interactions.
- La fonction de partition, sa stricte positivité et sa finitude pour β > 0, la loi de Gibbs normalisée et sa symétrie.
- Les fonctions de corrélation factorielles et leur identité contre les sommes sur k-uplets distincts ; les statistiques linéaires et les discrépances.
- Les fonctions de partition canonique et divisée par N!, y compris les domaines d’aire entière de la section 6.

POINTS À TRAITER
1. La valeur de Real.log à zéro ne modélise pas à elle seule une énergie infinie de collision. Choisis une définition cohérente hors collision et prouve que les collisions sont négligeables pour la loi, ou utilise une énergie étendue avec les justifications requises.
2. Prouve les mesurabilités et intégrabilités nécessaires avant d’utiliser Fubini, les espérances ou les densités. Une mesure n’est une probabilité qu’après preuve de la normalisation.
3. Fixe les conventions de signes et les facteurs 1/2, π, 2π et β. Ne confonds pas le modèle avec confinement dur du survey et la loi de Ginibre usuelle sur tout le plan ; toute identification exige son propre énoncé précis.
4. Introduis un type réutilisable de configuration localement finie et une topologie vague, ou un pont vérifié vers une construction existante. Ne suppose pas ces objets polonais sans preuve si cette propriété est utilisée plus tard.
5. Prépare les lemmes de transfert entre configuration étiquetée et mesure ponctuelle, sans imposer une énumération artificielle aux limites infinies.

CRITÈRE SPÉCIFIQUE
La mesure concrète et les constantes de normalisation doivent être reliées aux objets de tous les résultats ultérieurs. Une structure abstraite contenant déjà les conclusions attendues n’est pas une formalisation du gaz de Coulomb.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-02"></a>

## Mission 02 — Électrostatique plane, Gauss, Newton, troncature et Thomson

**Sources :** Section 4, (4.1)–(4.5), lemme 4.1 ; annexe D, Gauss et Newton.

**Prérequis de travail :** 01.

**Destination :** Bibliothèque analytique ; entrée groupée possible si le résultat est substantiel.

### Prompt autonome à copier

```text
MISSION 02 — ÉLECTROSTATIQUE PLANE, GAUSS, NEWTON, TRONCATURE ET THOMSON

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le socle électrostatique utilisé par les lois locales, le stress et la thermodynamique.

CIBLES
1. Les mesures uniformes sur les cercles et l’identité de Newton (D.3), y compris le cas sur le cercle et l’intégrabilité de la singularité logarithmique.
2. L’identité distributionnelle −Δg = 2πδ_0, la loi de Gauss faible (D.1), son extension aux tests lipschitziens et la formule de flux (D.2) lorsque la trace normale est justifiée.
3. Le potentiel du fond uniforme sur le disque et son expression quadratique à l’intérieur.
4. Les champs à charges étalées, à rayon fixe ou adaptatif, et le défaut de paire d_η : positivité, support et contrôle logarithmique.
5. L’expansion exacte d’énergie (4.3), avec intégrabilité, auto-énergie et correction du fond.
6. Le principe de Thomson (4.2), via projection hilbertienne, et la comparaison de troncatures du lemme 4.1, (4.4)–(4.5).

MÉTHODE
Sépare les faits d’analyse déterministe des applications aléatoires. Construis d’abord les lemmes à nombres finis de charges et à sources régulières, puis les passages à la limite nécessaires. Réutilise les API Hilbert, convolution et Fourier de Mathlib après vérification de leurs conventions.

VIGILANCES
- Ne donne pas un sens classique à un champ singulier sur tout le plan sans justifier l’espace fonctionnel.
- La formule de flux demande une condition de trace et de bord, pas seulement une égalité formelle de divergences.
- Les deux conventions de Fourier présentes dans le survey doivent avoir un pont explicite. Aucun facteur 2π ne peut être « absorbé » sans preuve.
- La comparaison avec les rayons de plus proche voisin exige leur mesurabilité, leur positivité hors collision et la bonne propriété de disjonction.

SORTIE SPÉCIFIQUE
Expose une API unique pour l’énergie locale fixe, l’énergie adaptative, le défaut de paire et la mesure positive V. Prouve leurs relations plutôt que d’utiliser le même symbole pour des quantités différentes.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-03"></a>

## Mission 03 — Rééchantillonnage radial et comparaisons de Gibbs

**Sources :** Section 3 : (3.1)–(3.4), lemme 3.1.

**Prérequis de travail :** 01, 02.

**Destination :** Brique réutilisable ; intégration dans l’entrée « lois locales ».

### Prompt autonome à copier

```text
MISSION 03 — RÉÉCHANTILLONNAGE RADIAL ET COMPARAISONS DE GIBBS

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le rééchantillonnage radial du lemme 3.1 et ses identités de comparaison, sans importer prématurément les estimations de comptage de la section 5.

CIBLES
- Les noyaux de déplacement radial sur une couronne et leur application indépendante aux particules d’une région U.
- La mesurabilité du noyau de remplacement, la contrainte de support U élargi contenu dans Σ_N et les événements invariants.
- La diminution moyenne de l’interaction par moyenne radiale et le coût exact du fond.
- L’inégalité de gain énergétique (3.3).
- L’identité adjointe utilisée dans la preuve et l’inégalité intégrée (3.4), avec toutes les hypothèses sur les poids et les événements.

TRAVAIL
1. Écris les noyaux probabilistes avec une orientation source/cible explicite. Vérifie que le sens de T appliqué à une fonction ou une densité est cohérent.
2. Prouve l’identité coordonnée par coordonnée par Tonelli/Fubini et contrôle les singularités des interactions.
3. Déduis les comparaisons de densités de Gibbs par Jensen dans le bon sens.
4. Fournis une version pour k particules prescrites, qui sera instanciée après les moments locaux dans la mission 05.
5. Si les lemmes 3.2 et 3.3 ne peuvent pas encore être prouvés, laisse leur statut dans le registre comme dépendance future ; n’ajoute pas de sorry dans cette bibliothèque.

CRITÈRE SPÉCIFIQUE
Le résultat doit concerner le noyau concret de déplacement du gaz, et pas un noyau arbitraire auquel on a supposé l’inégalité finale. Une formulation abstraite auxiliaire est utile seulement si son instanciation au modèle est également démontrée.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-04"></a>

## Mission 04 — Cellules de masse un, colliers et remplacement énergétique

**Sources :** Lemmes 4.2–4.5 ; (4.6)–(4.11).

**Prérequis de travail :** 01, 02 ; dualité de Gibbs à développer depuis D.

**Destination :** Briques communes aux lois locales et au principe variationnel.

### Prompt autonome à copier

```text
MISSION 04 — CELLULES DE MASSE UN, COLLIERS ET REMPLACEMENT ÉNERGÉTIQUE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les constructions géométriques et probabilistes de remplacement de la section 4.

CIBLES
1. Lemme 4.2 : partition d’un ensemble mesurable d’aire entière en cellules d’aire un, avec borne de la somme des logarithmes positifs des diamètres.
2. Lemme 4.3(1) : échantillonnage indépendant d’un point par cellule de masse un, permutation des labels, densité, entropie et énergie moyenne (4.6).
3. Lemme 4.3(2) : borne exponentielle globale servant à initialiser la descente.
4. Lemme 4.4 : colliers carrés entrants et sortants, densité entre 1/2 et 3/2, masse entière, traces normales et coût énergétique.
5. Borne de comptage par flux (4.10), sélection d’une bonne coupe et lemme 4.5 de gain énergétique moyen (4.11).

MÉTHODE
Le texte laisse certaines constructions géométriques très condensées. Développe réellement les preuves : partitions mesurables, cellules de diamètre contrôlé, traitement du reste et construction du champ sur chaque rectangle. Formalise les régimes « 1 ≪ L ≪ s » par des constantes et seuils explicites ou quantifiés avec leur dépendance.

Pour le remplacement, prouve que le choix du rayon et la loi q_X dépendent mesurablement de X. Une famille de témoins choisis individuellement ne suffit pas à construire un noyau de Markov. Établis les bornes de densité étiquetée, les facteurs n! et les estimations uniformes annoncées.

Installe au besoin la forme finie de la dualité de Gibbs (D.5) comme lemme partagé, avec ses hypothèses de positivité et d’intégrabilité ; ne suppose pas le principe variationnel infini E pour obtenir la borne globale.

VIGILANCES
Vérifie l’énoncé exact du lemme de partition pour les ensembles mesurables généraux et les cellules éventuellement non connexes. Si la preuve nécessite une restriction absente du survey, consigne le problème et cherche une preuve de l’énoncé original ; ne remplace pas silencieusement « mesurable » par « rectangle régulier ».

SORTIE SPÉCIFIQUE
La preuve de remplacement doit être utilisable avant toute loi locale : aucun recours circulaire à l’overcrowding ou à la conclusion du théorème A.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-05"></a>

## Mission 05 — Lois locales complètes, overcrowding, répulsion et corrélations

**Sources :** Théorème A, corollaire 2.1 ; lemmes 3.2–3.3 ; proposition 3.4 ; proposition 5.1 ; (5.1)–(5.3).

**Prérequis de travail :** 01–04.

**Destination :** Entrée Palomar principale : lois locales du gaz de Coulomb planaire.

### Prompt autonome à copier

```text
MISSION 05 — LOIS LOCALES COMPLÈTES, OVERCROWDING, RÉPULSION ET CORRÉLATIONS

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise intégralement le théorème A et le corollaire 2.1, puis prépare une entrée Palomar cohérente regroupant les lois locales et leurs conséquences microscopiques.

ORDRE LOGIQUE
1. Proposition 5.1 : une étape de descente à ordre aire, avec choix successif de C_0, M et R_0.
2. Initialisation globale par le lemme 4.3(2), itération en facteurs 8, grands rayons et rayons bornés : (5.2).
3. Lemme 3.2 : queue d’overcrowding et moments exponentiels des comptes (3.5)–(3.6).
4. Lemme 3.3 : moment exponentiel de l’énergie logarithmique des paires proches, local et global.
5. Proposition 3.4 : corrélations k-points et séparation à partir du rééchantillonnage et des moments désormais établis.
6. Comparaison des troncatures, discrépance de bande de bord (5.3), grandes fluctuations et statistiques lipschitziennes.

COUVERTURE OBLIGATOIRE
- (2.1) : moment exponentiel de l’énergie locale d’ordre R².
- (2.2) : discrépance sous-gaussienne à l’échelle R.
- (2.3) : pénalité renforcée pour les grandes fluctuations.
- (2.4) : contrôle des statistiques lipschitziennes avec la normalisation exacte.
- (2.5) : moments inverses des rayons et probabilité d’une paire proche, exposant β+2 et plage 0<s<β+2.
- (2.6) : borne de corrélation avec produit des distances tronquées à la puissance β, presque partout et pour chaque k fixé.
- Corollaire 2.1 à toute taille microscopique fixée.

VIGILANCES
Quantifie les constantes et leur dépendance en β, δ, k, s ou taille fixée. Elles doivent être uniformes en N et au centre quand le texte le demande. Traite les petits N, les supports admissibles et les cas dégénérés au lieu de les ignorer.

Ne prends pas l’overcrowding comme hypothèse pour démontrer la descente dont il découle. N’utilise pas d’indépendance entre carrés dans (5.3) : le texte utilise la convexité.

PALOMAR
Sélectionne les conclusions principales dans le Challenge. Les lemmes de construction restent dans la Solution ou la bibliothèque. Documente les sept composantes de couverture ; une preuve de la seule séparation n’est pas le théorème A complet.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-06"></a>

## Mission 06 — Stress exact et variations énergétiques locales

**Sources :** Section 8 : (8.1)–(8.9), lemmes 8.1–8.3.

**Prérequis de travail :** 01, 02, 05.

**Destination :** Entrée technique possible : stress exact et variations du gaz.

### Prompt autonome à copier

```text
MISSION 06 — STRESS EXACT ET VARIATIONS ÉNERGÉTIQUES LOCALES

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise la mesure de stress exacte et les estimations déterministes de variation qui alimentent toutes les fluctuations.

CIBLES
1. Les variations A(v), Q(v), le potentiel privé de l’auto-charge et les estimations harmoniques (8.2)–(8.3).
2. La mesure segment Λ_{x,y}, les corrections C_i et la mesure matricielle S_N de (8.4).
3. Lemme 8.1 : identité exacte A(v)=∫Dv:dS_N et contrôle local de la variation totale, puis la somme sur grille (8.6).
4. Lemme 8.2 : sandwich Piola–Thomson pour un flot préservant l’aire et rigide près des charges.
5. Lemme 8.3 : aplatissement local de la fonction de courant et borne de seconde variation (8.8).
6. Conséquences de moments locaux (8.1) depuis le corollaire 2.1.

MÉTHODE
Sépare soigneusement les identités déterministes pour toute configuration sans collision des bornes en espérance sous Gibbs. Les lemmes de stress ne doivent pas dépendre de la stationnarité des limites bulk qu’ils serviront à prouver.

Construis les mesures matricielles et leur variation totale de manière réellement locale. Prouve les intégrations par parties avec les cercles tronqués, les sauts de normales, les termes du fond et les annulations d’auto-énergie.

Pour les flots, démontre l’existence locale, les propriétés de Jacobien et les règles de transport utilisées. Explique les intervalles en temps sur lesquels les disques restent disjoints et la configuration reste dans le domaine. Le calcul du second ordre doit contrôler le reste nécessaire, pas seulement écrire une dérivée formelle.

CRITÈRE SPÉCIFIQUE
Conserve l’absence de reste en dérivées secondes dans la représentation exacte de A(v). Une estimation plus faible avec une perte en échelle peut casser les missions 08 et 11 : ne la substitue pas silencieusement au lemme 8.1.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-07"></a>

## Mission 07 — Identités de Gibbs, Stein, scores et variance lisse

**Sources :** Lemme 8.4, (8.10)–(8.15) ; outils D.

**Prérequis de travail :** 01, 05, 06.

**Destination :** Bloc probabiliste ; entrée groupée ou bibliothèque commune.

### Prompt autonome à copier

```text
MISSION 07 — IDENTITÉS DE GIBBS, STEIN, SCORES ET VARIANCE LISSE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les deux branches de l’intégration par parties de Gibbs : champs gradients et flots sans divergence.

CIBLES
1. L’identité maîtresse de changement de variables sous Gibbs, avec terme de divergence et justification de la différentiation sous l’intégrale.
2. Pour v=∇f : définition exacte du reste R_f, borne L² (8.10), approximation de fonction caractéristique (8.11) et estimation de second moment (8.12).
3. Pour w sans divergence : score A(w), quantité B_w, bootstrap de moments (8.13), dérivées première et seconde (8.14) avec observable extérieure invariante.
4. Borne de variance lisse invariante d’échelle (8.15), pour les tests dilatés et translatés dont le support reste dans le bulk.

POINTS ANALYTIQUES
- Vérifie les majorants près des collisions et les effets du bord avant chaque dérivation sous le signe intégral.
- Le lemme énonce des observables bornées mesurables : ne les remplace pas sans preuve par des observables différentiables. Utilise le changement de variables sur la densité pour obtenir les dérivées attendues.
- Pour appliquer ces identités à des observables non bornées, fournis les troncatures et passages à la limite avec les moments de la mission 05.
- Résous correctement l’équation différentielle de la fonction caractéristique, y compris les temps négatifs.
- Garde la covariance de référence ∫|∇f|²/(2πβ) et les normalisations exactes des statistiques.

SORTIE SPÉCIFIQUE
Expose les bornes dans une forme utilisable séparément par les traductions localisées et par le CLT. La borne uniforme (8.15) doit être démontrée dans le modèle fini, avant l’hypothèse de stationnarité d’une limite.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-08"></a>

## Mission 08 — Translations localisées, limites bulk et stationnarité

**Sources :** Proposition 9.1, (9.1)–(9.2) ; partie limites bulk du théorème B.

**Prérequis de travail :** 01, 05–07.

**Destination :** Entrée Palomar : limites bulk stationnaires ; peut être regroupée avec B.

### Prompt autonome à copier

```text
MISSION 08 — TRANSLATIONS LOCALISÉES, LIMITES BULK ET STATIONNARITÉ

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les translations localisées puis l’existence et les propriétés de base de toutes les limites bulk.

CIBLES
1. Construction du champ sans divergence égal à une translation sur un disque, nul au-delà de b=a exp(m), à coupure logarithmique.
2. Contrôle du flot et de ses dérivées.
3. Décomposition exacte de l’accélération convective en v_0+q ; bootstrap des scores donnant les facteurs m^{-1/2} et m^{-1}.
4. Proposition 9.1 : comparaison locale/extérieure de premier ordre (9.1) et différence symétrique de second ordre (9.2).
5. Tension des processus recentrés, existence des sous-limites, simplicité, passage des moments locaux et stationnarité.
6. Intensité exactement un et transfert de (8.15) aux limites.

VIGILANCES
Dans les comparaisons, garde l’observable extérieure G et sa région de dépendance : elle est essentielle à l’hyperuniformité finie. Ne prouve pas seulement le cas G=1.

La tension et les passages de moments demandent une topologie réelle sur les configurations, un résultat de compacité adapté et l’uniforme intégrabilité. Les évaluations de comptes sur des ensembles à bord ne sont pas toutes continues pour la topologie vague ; établis les conditions de bord ou passe par des tests continus.

Pour la stationnarité, respecte l’ordre : N tend vers l’infini à a,m fixés, puis m tend vers l’infini. L’intensité un doit découler de la statistique lisse centrée et de la stationnarité, pas d’une hypothèse ajoutée.

Pas d’hypothèse d’unicité, d’ergodicité ou de mélange. Les centres bulk peuvent varier avec N comme dans l’énoncé.

SORTIE SPÉCIFIQUE
À ce stade, marque le théorème B comme partiellement couvert : la variance périmétrique et la rigidité nécessitent encore la mission 09, et l’hyperuniformité finie la mission 10.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-09"></a>

## Mission 09 — Transfert spectral, variance périmétrique et rigidité du nombre

**Sources :** Annexe A, (A.1)–(A.3), théorème A.1 ; conclusions infinies de B.

**Prérequis de travail :** 01 et analyse de Fourier ; application concrète après 07–08.

**Destination :** Entrée autonome possible : transfert spectral ; puis entrée B.

### Prompt autonome à copier

```text
MISSION 09 — TRANSFERT SPECTRAL, VARIANCE PÉRIMÉTRIQUE ET RIGIDITÉ DU NOMBRE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise d’abord le théorème abstrait de transfert spectral de l’annexe A, puis applique-le aux limites bulk du gaz.

CIBLES ABSTRAITES
Pour un processus ponctuel stationnaire à intensité un et moments locaux d’ordre deux :
- construire les objets de corrélation et la mesure spectrale positive S ;
- prouver les identités de variance (A.1)–(A.2) et l’identité (A.3) pour les tests réels pairs de Schwartz ;
- établir les bornes de masse de S sur les boules translatées ;
- à partir d’un seul test lisse ψ d’intégrale non nulle avec variance uniformément bornée sur les dilatations, obtenir S(B_u)≤Cu⁴ aux petites fréquences ;
- obtenir Var X(B(x,R))≤CR pour R≥1 ;
- construire la reconstruction du nombre de points dans tout ensemble borélien borné depuis la configuration extérieure.

MÉTHODE
Développe le pont Campbell/Palm/corrélation nécessaire sans importer l’énergie renormalisée de la mission 13 : évite une dépendance circulaire. Prouve les hypothèses du théorème de représentation spectrale réellement utilisé ; une mesure signée de corrélation n’est pas automatiquement une mesure finie.

Pour les disques, prouve la borne de décroissance de Fourier par l’argument d’oscillation de l’annexe A ou un résultat exact de Mathlib. Vérifie indépendamment le paragraphe final de l’annexe D sur Bessel : une asymptotique oscillante ne se remplace pas par une équivalence positive sans oscillation. Le contrôle requis est une majoration uniforme, pas une fausse équivalence.

Pour la rigidité, formalise les moyennes de coupures multi-échelles, les covariances, le passage presque sûr et la mesurabilité par rapport à la tribu extérieure. Explicite l’ordre des quantificateurs : pour chaque ensemble A fixé, l’égalité vaut presque sûrement ; ne renforce pas cela en une simultanéité non démontrée sur tous les boréliens.

APPLICATION
Instancie le théorème aux limites de la mission 08 grâce à la borne lisse de 07. Ne laisse pas l’application au gaz sous forme conditionnelle dans l’entrée qui annonce le théorème B.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-10"></a>

## Mission 10 — Hyperuniformité quantitative en volume fini

**Sources :** Théorème B, (2.7) ; fin de section 9.

**Prérequis de travail :** 05, 07, 08 ; indépendante de la conclusion spectrale de 09.

**Destination :** Entrée Palomar : hyperuniformité finie, ou regroupement final B.

### Prompt autonome à copier

```text
MISSION 10 — HYPERUNIFORMITÉ QUANTITATIVE EN VOLUME FINI

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise la borne finie uniforme :

E[D(B(x,R))²] ≤ C R² (log R)^(-2/3)

pour les disques bulk et les rayons suffisamment grands du théorème B.

ÉTAPES
1. Régularisation radiale du disque avec largeur logarithmique L et contrôle de la statistique lisse.
2. Découpage de l’anneau en secteurs de largeur comparable à L, avec géométrie des supports et recouvrements.
3. Bornes L⁴ des discrépances de secteurs et de leurs translatés par (5.3).
4. Séparation de la somme en parties proche et lointaine à l’aide du rayon T.
5. Régularisation paire à l’échelle t et écriture du résidu comme différence symétrique de translations.
6. Utilisation de (9.2) avec l’observable extérieure lointaine, puis estimation de la somme des covariances.
7. Choix de t=L^(1/3) et déduction de l’exposant −2/3 sur le second moment.

VIGILANCES
Lis les constantes et exposants dans le LaTeX ; l’extraction PDF peut transformer « (1/2) log R » en « 12 log R ». Vérifie algébriquement T=o(R), les inclusions dans le bulk et toutes les contraintes de Proposition 9.1.

La proposition 9.1 est formulée pour des observables bornées alors que les comptes et les sommes utilisés ici ne le sont pas : prouve le prolongement nécessaire par troncature et contrôle de moments.

Les constantes doivent être indépendantes de N et du centre dans le régime annoncé. Ce résultat porte sur le second moment de la discrépance, pas seulement sur une variance recentrée par son espérance exacte.

Ne remplace pas cette preuve par la variance d’une limite infinie. Ne revendique pas Var X_N(B(x,R))≤CR à N fini : cette borne plus forte n’est pas la conclusion du survey.

SORTIE SPÉCIFIQUE
Rassemble les missions 08–10 pour vérifier chaque composante de B : tension, simplicité, stationnarité, intensité, variance périmétrique infinie, rigidité et hyperuniformité quantitative finie. Si elles sont publiées séparément, leurs descriptions doivent expliciter cette répartition.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-11"></a>

## Mission 11 — Fluctuations GFF : CLT, convergence jointe et covariances

**Sources :** Théorème C, (2.8)–(2.9) ; section 10 ; annexe D.

**Prérequis de travail :** 05–08 ; Fourier/Plancherel et convergence en loi.

**Destination :** Entrée Palomar : fluctuations GFF des limites bulk.

### Prompt autonome à copier

```text
MISSION 11 — FLUCTUATIONS GFF : CLT, CONVERGENCE JOINTE ET COVARIANCES

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le théorème C dans son périmètre exact : grandes échelles dans toute sous-limite bulk, sans hypothèse d’unicité, d’ergodicité ou de mélange.

CIBLES
Pour f réel lisse à support compact et X une limite bulk, formalise Y_R(f)=X(f(·/R))−R²∫f et démontre :
- la convergence en loi vers une gaussienne centrée de variance ∫|∇f|²/(2πβ) ;
- la convergence jointe pour toute famille finie ;
- la convergence des covariances vers ∫∇f·∇k/(2πβ).

ARCHITECTURE
1. Régulariser la mesure de stress par un mollificateur et établir ses moments locaux uniformes.
2. Prouver l’estimation de sommabilité sur les listes d’échelles à croissance au moins géométrique : (10.1).
3. Contrôler les erreurs de Stein et de second moment par convolution avec le Hessien dilaté, avec l’erreur de régularisation en O(1/R).
4. Utiliser Plancherel après localisation dans une grande fenêtre et sommer les carrés des erreurs.
5. Passer à la limite bulk à liste d’échelles et fenêtre fixées, avec l’uniforme intégrabilité justifiée.
6. Utiliser la stationnarité puis envoyer la fenêtre à l’infini.
7. Déduire l’annulation de l’erreur à toute grande échelle par l’argument de sous-suite doublante.
8. Conclure par Lévy, Cramér–Wold et polarisation.

VIGILANCES
La convergence en loi seule ne donne pas les covariances. Utilise l’estimation de second moment et les contrôles d’intégrabilité appropriés. Traite aussi les tests dont la variance limite est nulle.

La covariance de Dirichlet décrit le champ de fluctuations de charge ; si tu introduis un GFF comme distribution aléatoire, démontre le lien par le Laplacien. Ne prétends pas avoir construit un champ aléatoire dans un espace de distributions si tu as seulement prouvé les lois finidimensionnelles annoncées.

Ne transforme pas l’ordre de limites en un CLT simultané à N fini le long de toute suite R_N : c’est un prolongement distinct, discuté en section 11.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-12"></a>

## Mission 12 — Limite thermodynamique et indépendance du domaine

**Sources :** Théorème D, (2.10) ; section 6, lemme 6.1 et (6.1)–(6.2).

**Prérequis de travail :** 01, 02, 04 ; dualité finie de Gibbs.

**Destination :** Entrée Palomar : limite thermodynamique du jellium planaire.

### Prompt autonome à copier

```text
MISSION 12 — LIMITE THERMODYNAMIQUE ET INDÉPENDANCE DU DOMAINE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le théorème D en suivant la superadditivité Swiss-cheese et les deux arguments de pavage du survey.

CIBLES
1. L’identité combinatoire factorielle (6.1) sur les nombres de particules imposés dans des morceaux disjoints.
2. L’annulation moyenne des interactions croisées : neutralité et symétrie radiale des gaz sur des disques, espérance nulle du défaut des cellules échantillonnées.
3. Lemme 6.1 de superadditivité exacte avec coût du reste en somme de logarithmes de diamètres.
4. Finitude du candidat limite obtenu comme limsup sur les disques.
5. Borne inférieure par remplissage multi-échelles par disques d’aires entières.
6. Borne supérieure en insérant le domaine dans un grand disque puis en remplissant son complément.
7. Existence d’une limite indépendante de la forme et expansion de log Z par Stirling.

HYPOTHÈSES À PRÉSERVER
Les domaines Ω_N sont ouverts bornés, d’aire entière N, contenus dans B(0,A√N), et leur bande de bord d’épaisseur fixée a une aire o(N), selon l’énoncé exact. N’impose pas silencieusement convexité, connexité, frontière lisse ou forme carrée.

Contrôle les quantificateurs : choisir d’abord ε, le nombre d’échelles et les rayons, puis N suffisamment grand. Les pertes de bandes et le coût du reste doivent tendre vers zéro dans cet ordre. Traite les restes vides et les cellules d’aire entière.

Lis la formule (2.10) dans le LaTeX : les signes et parenthèses de N log N, du terme N et de f_1(β) sont essentiels. Vérifie la cohérence avec K=Z/N! et N^{-1}log K→−f_1(β).

SORTIE SPÉCIFIQUE
Cette branche ne doit pas dépendre artificiellement des résultats de fluctuations ou de la cristallisation. Les outils de cellules, Newton et Gibbs finis doivent suffire si l’argument du texte est complet.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-13"></a>

## Mission 13 — Palm, énergie renormalisée et équivalence électrique

**Sources :** Définition 2.2 ; lemme 7.1 ; annexe B, (B.1)–(B.2).

**Prérequis de travail :** 01, 02 ; socle de corrélation/spectral de 09, sans son application au gaz.

**Destination :** Entrée Palomar : équivalence des énergies de processus stationnaires.

### Prompt autonome à copier

```text
MISSION 13 — PALM, ÉNERGIE RENORMALISÉE ET ÉQUIVALENCE ÉLECTRIQUE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise l’énergie renormalisée des processus stationnaires, sa définition par Palm et noyau de chaleur, et son équivalence avec l’énergie électrique.

CIBLES
1. Mesure de Palm réduite, mesure des voisins D et formule de Campbell, avec conventions d’intensité vérifiées.
2. Définition de W(P) par la limite de (2.13), incluant le domaine de définition et la valeur +∞ hors domaine.
3. Existence de cette limite via la variance du champ lissé et sa monotonie en coupure temporelle.
4. Extensions conjointement stationnaires (X,E), divergence, rotationnel, énergie W_η et définition précise de l’infimum.
5. Intensité un, moments locaux d’ordre deux, existence du champ minimisant à moyenne nulle et propriété d’unicité exacte.
6. Identité spectrale (B.1), changement de rayon (B.2), récupération des charges ponctuelles (7.3), monotonie corrigée, semi-continuité inférieure et borne inférieure uniforme.

MÉTHODE
Sépare le socle spectral général de la mission 09 de son théorème de transfert : l’équivalence d’énergie ne doit pas supposer l’hyperuniformité du gaz. Justifie les limites, la compacité des lois de champs en topologie faible locale et le passage des équations distributionnelles.

Choisis un espace de valeurs étendues permettant les énergies négatives et +∞ ; ENNReal seul ne convient pas à W. Justifie les soustractions : évite toute opération indéfinie du type ∞−∞.

VIGILANCES
Audite les constantes πη²/2, le logarithme d’auto-énergie et la constante d’Euler. Compare l’ensemble de la mission au minimum triangulaire négatif annoncé plus loin. Si une inclusion de valeurs telle que « W(P)∈[0,+∞] » contredit la normalisation globale, consigne-la au lieu d’en faire une hypothèse.

Ne suppose pas qu’un champ harmonique stationnaire de moment fini est nul : traite l’éventuelle composante constante et la condition de moyenne qui sélectionne le minimiseur.

SORTIE SPÉCIFIQUE
Une API publique d’énergie renormalisée avec preuves des identités et propriétés topologiques réellement utilisées dans E et F. Les affirmations de compacité des sous-niveaux doivent être prouvées dans le bon espace, pas déduites d’une semi-continuité seule.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-14"></a>

## Mission 14 — Entropie spécifique et principe variationnel de Leblé–Serfaty

**Sources :** Théorème E, (2.11)–(2.15), section 7.2 et (7.6)–(7.9).

**Prérequis de travail :** 01, 02, 04, 12, 13 ; dualité d’entropie de D.

**Destination :** Entrée Palomar : principe variationnel de la libre énergie.

### Prompt autonome à copier

```text
MISSION 14 — ENTROPIE SPÉCIFIQUE ET PRINCIPE VARIATIONNEL DE LEBLÉ–SERFATY

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le théorème E en reliant rigoureusement le modèle fini, l’entropie spécifique et l’énergie renormalisée.

CIBLES
1. Processus de Poisson d’intensité un et ses restrictions ; distinguer la loi de Poisson entière de son secteur à n points, qui est une sous-probabilité.
2. Entropie relative, dualité de Donsker–Varadhan (D.4), forme de Gibbs (D.5), chaîne, convexité, conditionnement et tensorisation requis.
3. Entropie spécifique ent(P|Π), sa définition exacte dans le survey, ses propriétés et la justification des limites/suprema utilisés.
4. Processus empirique de translations P_N(X), mesurabilité, tension et stationnarité asymptotique ; ne pas le déclarer exactement stationnaire pour N fini.
5. Borne de cumulants de Poisson (7.6), borne inférieure d’entropie et borne inférieure d’énergie (7.7)–(7.8).
6. Suite de récupération par colliers sortants avec énergie et entropie contrôlées, traitement de l’événement de bonne frontière et de sa probabilité.
7. Semi-continuité, compacité des sous-niveaux, identité min F_β=1+f_1(β), existence et compacité de M_β, propriété des limites des processus empiriques moyens.

VIGILANCES
La normalisation Poisson e^{-N}, le facteur N! et le terme 1 dans 1+f_1(β) doivent être dérivés, pas ajoutés par convention.

Ne confonds pas la loi aléatoire P_N(X), son espérance sous Gibbs et une limite bulk à centre déterministe. Vérifie la compacité exacte du K_0 utilisé dans la preuve et les conditions topologiques sur les évaluations de comptes.

Pour la récupération, justifie toutes les mesurabilités de sélection et les bornes de conditionnement. La petite probabilité du mauvais événement doit compenser les termes logarithmiques divergents en η. Formalise l’ordre η=R^{-4}, L≈√R et les erreurs o(R²).

PALOMAR
La Solution peut utiliser les briques partagées ; le Challenge doit présenter des notions usuelles et leurs hypothèses de manière auditables. Si la preuve reste conditionnée à une suite de récupération non démontrée, elle ne certifie pas E : marque-la comme réduction conditionnelle distincte.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-15"></a>

## Mission 15 — Théorème C.1 existant : audit, certificats et entrée Palomar

**Sources :** Annexe C entière : C.1, C.2–C.6, (C.1)–(C.23) et certificats.

**Prérequis de travail :** 00 ; bibliothèque Hyperu existante ; indépendante des branches probabilistes.

**Destination :** Première entrée conseillée : minorants gaussiens optimaux pour A₂.

### Prompt autonome à copier

```text
MISSION 15 — THÉORÈME C.1 EXISTANT : AUDIT, CERTIFICATS ET ENTRÉE PALOMAR

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Réutilise et audite la formalisation existante de C.1. Ne réécris pas tout si les preuves sont déjà présentes. Termine sa préparation Palomar en supprimant Lean.ofReduceBool de toutes les dépendances utiles.

CIBLES
- Énoncé exact : pour chaque α>0, existence d’un minorant de Schwartz réel radial de exp(−πα|x|²), à transformée de Fourier réelle non négative, contact sur A₂\{0} et annulation sur A₂*\{0}.
- Vérification de la correspondance avec MinorantAt et theorem_C1.
- Couverture des lemmes C.2 et C.3, du certificat C.4, de l’interpolation infinie C.5 et des bornes C.6, qu’ils existent sous ces noms ou sous des noms différents.
- Contrôle des paramètres α≥1 et du passage à tout α>0 selon l’argument réel du projet.
- Audit des données, générateurs, subdivisions, queues de séries, arrondis et ponts vers les objets analytiques.

REMPLACEMENT DES CALCULS NATIFS
1. Mesure quelques certificats représentatifs avec decide ou decide +kernel si disponible.
2. Si nécessaire, découpe en blocs et prouve leur assemblage exhaustif.
3. Remplace les comparaisons rationnelles coûteuses par des preuves arithmétiques exactes ou une représentation entière/dyadique avec théorème de correction.
4. Tu peux conserver un générateur natif ou externe, mais les certificats acceptés doivent être vérifiés sans faire confiance à ce générateur.
5. Si tu construis un vérificateur prouvé correct, prouve aussi son acceptation de chaque certificat sans native_decide : c’est indispensable.
6. Évalue cbv seulement si disponible et adapté à la version utilisée.

INTERDICTIONS
Aucun remplacement par decide +native, axiome personnalisé, hypothèse « les certificats sont valides », nombre fini de valeurs de α ou réduction de la plage de paramètres. Un audit qui ne trouve plus le texte « native_decide » ne suffit pas : inspecte les axiomes transitifs de theorem_C1.

PALOMAR
Prépare un Challenge indépendant de la machinerie Hyperu, une Solution qui fournit les ponts de définitions, la configuration Comparator et les métadonnées. Le certificat arithmétique et le survey peuvent être cités comme sources ; le PDF n’est pas une pièce obligatoire. Conserve les normalisations Fourier de l’annexe C.

CRITÈRE SPÉCIFIQUE
Compilation, comparaison et axiomes doivent être vérifiés sur le résultat final, pas seulement sur quelques certificats. Le registre de couverture doit indiquer quelles parties de C.2–C.6 sont directement formalisées et lesquelles sont remplacées par une autre preuve complète.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-16"></a>

## Mission 16 — Minimum triangulaire et classification des états fondamentaux

**Sources :** Proposition 7.2 ; (7.4)–(7.5) et partie (2.16) de F.

**Prérequis de travail :** 09 socle spectral, 13, 15 ; géométrie des réseaux.

**Destination :** Entrée Palomar : minimiseurs stationnaires de l’énergie coulombienne.

### Prompt autonome à copier

```text
MISSION 16 — MINIMUM TRIANGULAIRE ET CLASSIFICATION DES ÉTATS FONDAMENTAUX

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le passage des minorants gaussiens à l’optimalité triangulaire, puis la classification exacte des minimiseurs stationnaires.

CIBLES
1. Réseau A₂ de covolume un, dual, rotations et loi de phase uniforme sur une cellule fondamentale.
2. Sommes gaussiennes sous Palm, application de C.1, positivité spectrale (A.3) et sommation de Poisson avec conventions compatibles.
3. Positivité de b(s)=D(p_s)−D_triangle(p_s) pour chaque s>0 et intégration (7.5), y compris les cas d’énergie infinie.
4. Valeur W_min=W(P_0)=H(0)/2 via le potentiel périodique moyen nul sur le tore.
5. Cas d’égalité : contact aux six plus proches voisins, absence de distances inférieures à d, propagation du réseau et absence de points supplémentaires.
6. Désintégration de la loi stationnaire en mélanges d’orientations avec phase uniforme, exactement comme dans (2.16).

VIGILANCES
L’optimalité de l’énergie ne donne pas automatiquement la classification des cas d’égalité. Formalise séparément les étapes spectrales, Palm et géométriques.

Vérifie les échanges somme/intégrale et les limites en température gaussienne. La continuité de b(s) et le passage d’une intégrale nulle à b(s)=0 doivent être établis.

L’intensité moyenne un ne suffit pas à elle seule à exclure une composante vide d’un processus stationnaire. Justifie les propriétés presque sûres requises par la finitude/minimalité de l’énergie et la classification. Ne suppose pas l’ergodicité pour simplifier le mélange d’orientations.

Construis une orientation et une phase mesurables, ou une formulation équivalente avec preuve de désintégration. La conclusion ne doit pas seulement dire « presque sûrement une copie du réseau » sans identifier la loi stationnaire correspondante.

CRITÈRE SPÉCIFIQUE
Le Challenge distingue l’inégalité d’énergie et la classification complète. Tant que la seconde manque, ne présente pas l’entrée comme une preuve de tout (2.16).

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-17"></a>

## Mission 17 — Limite de température nulle et concentration jointe

**Sources :** Théorème F complet ; section 7.3 ; (7.10) et (2.17).

**Prérequis de travail :** 04, 12–14, 16.

**Destination :** Entrée Palomar : cristallisation à température nulle du gaz fini.

### Prompt autonome à copier

```text
MISSION 17 — LIMITE DE TEMPÉRATURE NULLE ET CONCENTRATION JOINTE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les conclusions thermodynamiques et probabilistes du théorème F au-delà de la seule classification des minimiseurs.

CIBLES
1. Loi d’essai triangulaire sur Σ_N : hexagones de Voronoï internes, reste de bord, déplacements radiaux de taille ε et permutation des labels.
2. Champ d’essai à flux normal nul sur les faces, contrôle énergétique et entropique, puis borne uniforme de partition (7.10).
3. Limite β^{-1}(1+f_1(β))→W_min quand β→∞.
4. Toute famille P_β* de minimiseurs de F_β s’accumule sur M_∞ dans le sens topologique précis.
5. Pour toute suite jointe N→∞, β_N→∞ et tout fermé F disjoint de M_∞, borne supérieure exponentielle (2.17) à vitesse β_N N avec le taux exact du survey.

VIGILANCES
Préserve l’uniformité de la borne d’essai en N et β et l’ordre des limites en ε. Justifie le coût du reste de bord, l’aire entière et les erreurs O(N^{-1/2}log(2N)).

Pour la concentration, prouve le passage de la borne déterministe d’énergie à l’infimum contraint, l’estimation de la masse de référence et la positivité du gap sur le fermé. Un fermé disjoint d’un ensemble de minimiseurs ne donne pas un gap positif sans la compacité pertinente.

Traite les fermés vides et les infima infinis dans un espace de valeurs étendues cohérent. Distingue la convergence des mesures minimisantes, la loi du processus empirique et la convergence d’une configuration locale.

Ne revendique aucune cristallisation à température finie, aucune orientation unique et aucune commutation automatique des limites. Le résultat autorise des mélanges d’orientations.

PALOMAR
Le titre et les déclarations sélectionnées doivent annoncer le théorème F réellement couvert. Si les missions 16 et 17 sont deux entrées, documente leur relation dans les métadonnées et importe leurs preuves dans la bibliothèque de Solution, sans utiliser l’enregistrement Palomar comme substitut à une dépendance Lean.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-18"></a>

## Mission 18 — Résultats complémentaires présentés en section 11

**Sources :** Section 11, points (1)–(7), et références correspondantes.

**Prérequis de travail :** Selon le complément ; audit préalable obligatoire.

**Destination :** Extensions séparées, jamais nécessaires pour déclarer A–F couverts.

### Prompt autonome à copier

```text
MISSION 18 — RÉSULTATS COMPLÉMENTAIRES PRÉSENTÉS EN SECTION 11

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Traite les résultats supplémentaires mentionnés dans les perspectives sans confondre assertions démontrées dans le survey, résultats cités et conjectures. Cette mission ne demande pas de résoudre les problèmes ouverts.

PREMIÈRE ÉTAPE OBLIGATOIRE
Établis une table avec, pour chaque affirmation mathématique de la section 11 : énoncé exact, statut dans le texte, référence primaire, preuve locale disponible ou non, dépendances et possibilité de formalisation séparée. Ne te fonde pas sur une simple phrase « les arguments s’étendent ».

CANDIDATS À TRAITER SUCCESSIVEMENT
A. Borne supérieure de grandes déviations à β fixé et concentration exponentielle autour de M_β, présentées comme extractibles des ingrédients de section 7. Formalise d’abord ce complément, si les missions 12–14 sont achevées : couverture finie, cumulants Poisson, énergie et bon taux. Ne l’appelle pas « principe complet de grandes déviations » sans borne inférieure.
B. Mélanges de gaussiennes et potentiels complètement monotones : Bernstein–Widder, échange des intégrales et inégalité d’énergie, puis variantes Riesz dans leurs régimes précis. Distingue inégalité d’énergie mélangée et existence d’une unique fonction auxiliaire de Schwartz pour le potentiel mélangé. Ne fusionne pas 0<s<2, s=2 et s>2.
C. Expression de W_min par la fonction eta de Dedekind, après vérification des conventions et de la formule exacte. Une valeur décimale demande une borne numérique certifiée ; une approximation imprimée n’est pas une preuve.
D. DLR, CLT simultané fini, fonds non constants, principe complet de grandes déviations et termes de libre énergie d’ordre inférieur : crée pour chacun un objectif précis et une interface de sources ; s’il manque une preuve dans le projet, indique explicitement qu’un chantier supplémentaire fondé sur la littérature est requis.
E. Spectre harmonique, module de cisaillement et assertions de type Mermin–Wagner : distingue un calcul dans un modèle harmonique linéarisé d’un théorème sur la mesure de Gibbs complète. Ne transporte pas les conclusions de l’un à l’autre sans justification.

HORS OBJECTIF DE PREUVE AUTOMATIQUE
Conserve comme questions ouvertes ou perspectives, selon le texte et les sources : unicité générale des limites bulk, variance périmétrique uniforme à N fini pour β général, ordre cristallin à température finie et scénario de fusion. Ne les « formalise » pas en les ajoutant comme axiomes.

EXÉCUTION
Cette mission produit la classification et les interfaces de suivi. Les missions 20–27 ci-dessous donnent des prompts distincts pour les compléments cohérents. Ne prétends pas avoir formalisé ces compléments après leur seul inventaire et ne gonfle pas le périmètre d’une entrée A–F.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-19"></a>

## Mission 19 — Assemblage intégral, audit de couverture et préparation des entrées

**Sources :** Tout le survey et toutes les missions précédentes.

**Prérequis de travail :** 00–17 ; inventaire 18 pour le périmètre complémentaire.

**Destination :** Configurations Palomar définitives par bloc ; aucune publication automatique.

### Prompt autonome à copier

```text
MISSION 19 — ASSEMBLAGE INTÉGRAL, AUDIT DE COUVERTURE ET PRÉPARATION DES ENTRÉES

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Vérifie que la bibliothèque prouve effectivement tous les résultats annoncés comme couverts, puis prépare les entrées Palomar par famille cohérente.

AUDIT MATHÉMATIQUE
1. Compare les sources LaTeX actuelles au snapshot initial et actualise l’inventaire sans perdre les anciennes correspondances.
2. Pour chaque composante de A–F, chaque lemme numéroté et chaque outil utilisé des annexes, pointe vers une preuve Lean achevée ou un résultat Mathlib précis.
3. Identifie les réductions conditionnelles, les hypothèses supplémentaires, les déclarations encore sans preuve et les cas limites oubliés. Aucun de ces éléments ne doit être masqué par un intitulé « complet ».
4. Vérifie toutes les normalisations, les domaines, les ordres de limites, les constantes uniformes, les propriétés presque sûres et les espaces topologiques.
5. Confirme que le survey ne s’est pas transformé en une théorie abstraite dont les classes supposent les conclusions. Chaque interface utilisée dans une entrée concrète doit être instanciée dans le modèle exact.

AUDIT TECHNIQUE
- Compilation reproductible avec dépendances épinglées.
- Audit des axiomes de chaque déclaration sélectionnée, transitivement.
- Absence d’imports du Challenge dans la chaîne des preuves.
- Comparaison des Challenge et Solution avec les outils officiels.
- Vérification des noms, types et définitions nécessaires aux déclarations.
- Contrôle des règles de fichiers, du schéma des métadonnées et des liens bibliographiques.
- Recherche des artefacts locaux indispensables mais non reproductibles.

ENTRÉES PROPOSÉES
C.1 ; lois locales A ; stress/identités si intérêt autonome ; limites bulk et B ; transfert spectral s’il mérite une entrée autonome ; GFF C ; thermodynamique D ; équivalence des énergies ; principe variationnel E ; minimum/classification ; concentration à température nulle F. Fusionne ou scinde selon la taille de l’énoncé et l’intérêt mathématique réel, pas pour multiplier artificiellement les enregistrements.

Un identifiant Palomar par configuration. Réutilise le même dépôt et le même projet Lean quand cela convient, mais des chemins stables pour les configurations. Les dépendances d’une Solution restent des preuves Lean ordinaires, pas des références à un badge.

PÉRIMÈTRE DE FICHIERS
Modifie uniquement le dossier Lean. Pour les étapes imposant une licence à la racine, un miroir GitHub ou un workflow hors de ce dossier, documente précisément les changements restants. Prépare dans Lean les instructions du workflow complet officiel si son exécution n’est pas autorisée ou accessible.

RAPPORT FINAL
Produis un tableau de couverture final, les sorties des audits, le statut de chaque configuration et la liste des opérations distantes restantes. Ne soumets pas, ne pousse pas et n’enregistre rien sur Palomar. N’affirme pas que « tout le survey » est formalisé si des résultats numérotés restent conditionnels ou si seuls A–F sont couverts.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-20"></a>

## Mission 20 — Concentration exponentielle à température positive

**Sources :** Section 11(4) : borne supérieure et concentration à β fixé.

**Prérequis de travail :** 12–14 ; inventaire 18.

**Destination :** Entrée complémentaire : borne supérieure de grandes déviations.

### Prompt autonome à copier

```text
MISSION 20 — CONCENTRATION EXPONENTIELLE À TEMPÉRATURE POSITIVE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise le complément de section 11(4) donnant une borne supérieure de grandes déviations à β fixé et la concentration exponentielle autour de M_β. Ne revendique pas un principe complet de grandes déviations.

CIBLES
Pour chaque β>0 fixé, et chaque fermé F de l’espace des lois de configurations, démontre la borne supérieure à vitesse N avec coût F_β(P)−(1+f_1(β)), suivant l’énoncé exact du texte. Déduis la concentration hors de chaque voisinage ouvert de M_β avec un taux strictement positif.

ÉTAPES
1. Reprends le processus empirique aléatoire P_N, sa compacité déterministe pertinente et la borne de cumulants de Poisson (7.6).
2. Construis des voisinages locaux détectant le coût d’entropie par des observables bornées continues.
3. Combine les bornes d’énergie tronquée avec les bornes de Poisson, en justifiant les choix de troncature et l’ordre des limites.
4. Passe à une couverture finie du fermé dans la partie compacte pertinente ; traite séparément la queue d’énergie utilisée par le texte.
5. Normalise par la fonction de partition de la mission 12.
6. Déduis la positivité du gap à l’extérieur d’un voisinage de M_β par les propriétés topologiques réellement prouvées en 14.

VIGILANCES
L’identité variationnelle du minimum seule ne démontre pas cette borne. Vérifie la puissance de β dans le coût et la vitesse : ne transpose pas la vitesse β_N N de la limite froide.

Prends en compte les fermés vides et les infima infinis. Distingue la loi de P_N(X), son espérance et une limite bulk. Si la compacité K_0 du texte nécessite une correction, explique-la avant de l’utiliser.

SORTIE SPÉCIFIQUE
Une entrée peut annoncer cette borne supérieure et la concentration ; ni la borne inférieure sur les ouverts, ni la libre énergie à ordre logarithmique ne sont incluses ici.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-21"></a>

## Mission 21 — Potentiels complètement monotones et variantes Riesz

**Sources :** Section 11(6)–(7) ; conséquence des minorants gaussiens.

**Prérequis de travail :** 15–16 ; 13 pour les régimes renormalisés ; inventaire 18.

**Destination :** Entrée complémentaire : conséquences d’optimalité universelle.

### Prompt autonome à copier

```text
MISSION 21 — POTENTIELS COMPLÈTEMENT MONOTONES ET VARIANTES RIESZ

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les conséquences des inégalités gaussiennes pour les potentiels complètement monotones et les noyaux de Riesz, en distinguant leurs domaines de définition.

CIBLES
1. Représentation de Bernstein–Widder pour la classe exacte de potentiels utilisée, ou réutilisation d’un résultat Mathlib dont tu vérifies intégralement les hypothèses.
2. Inégalité d’énergie gaussienne issue de C.1, puis intégration contre une mesure positive en paramètre.
3. Formule de mélange gaussien du noyau |x|^{-s}, avec constantes et conditions d’intégrabilité.
4. Résultats séparés pour le régime sommable s>2 dans le plan et pour l’énergie renormalisée longue portée 0<s<2. Le cas s=2 doit être examiné séparément et n’est pas implicitement inclus.

MÉTHODE
Définis d’abord les classes de configurations ou de processus et la notion d’énergie effectivement comparée. Une inégalité pour processus stationnaires n’est pas automatiquement une inégalité pour toute configuration déterministe d’une densité donnée : démontre le pont si l’entrée annonce ce second périmètre.

Traite les divergences au voisinage des charges et à l’infini par troncatures et normalisations. Applique Tonelli aux quantités positives appropriées ; ne soustrais pas deux intégrales infinies. Identifie les hypothèses nécessaires au potentiel mélangé.

Ne prétends pas construire une unique fonction auxiliaire de Schwartz pour chaque potentiel complètement monotone en ayant seulement intégré les inégalités d’énergie gaussiennes. Le survey distingue ces deux affirmations.

Précise séparément optimalité, existence d’un minimiseur et classification des cas d’égalité. L’intégration d’inégalités ne transmet pas sans argument toutes les conclusions de rigidité.

SORTIE SPÉCIFIQUE
Prépare une configuration par famille réellement démontrée si leurs hypothèses diffèrent. Si le transfert au régime renormalisé exige un théorème supplémentaire de la littérature, formalise ce théorème ou marque clairement l’extension comme inachevée.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-22"></a>

## Mission 22 — Expression exacte et approximation certifiée du minimum triangulaire

**Sources :** Section 11(6) : formule de W_min par eta de Dedekind.

**Prérequis de travail :** 13, 16 ; analyse modulaire pertinente ; inventaire 18.

**Destination :** Entrée complémentaire ou ajout à l’entrée du minimum.

### Prompt autonome à copier

```text
MISSION 22 — EXPRESSION EXACTE ET APPROXIMATION CERTIFIÉE DU MINIMUM TRIANGULAIRE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise l’expression exacte du minimum triangulaire en termes de la fonction eta de Dedekind, puis sa valeur numérique avec erreur certifiée si les outils nécessaires sont disponibles.

ÉTAPES
1. Retrouve dans le LaTeX la formule exacte, les racines, puissances, modules et facteurs de normalisation. Identifie la référence primaire et la convention de covolume.
2. Définis la fonction eta dans le domaine requis ou réutilise l’API Mathlib ; prouve la convergence et la non-annulation nécessaires au logarithme du module.
3. Démontre la formule de potentiel périodique ou de limite de Kronecker qui relie H(0)/2 à eta, sans la supposer comme axiome.
4. Transporte la formule au réseau de covolume un réellement utilisé par la bibliothèque.
5. Si tu annonces des décimales, construis une borne rationnelle bilatérale avec une erreur explicite sur le produit ou la série et sur le logarithme.

VIGILANCES
Le nombre imprimé dans le survey est une approximation, pas une définition de W_min. Ne prouve pas sa valeur en redéfinissant le minimum par cette constante.

Une formule pour une autre convention de Fourier, d’énergie ou de covolume peut différer d’un terme logarithmique. Prouve les conversions et garde la correspondance avec la mission 13.

La formule exacte et l’approximation certifiée sont deux livrables distincts. Tu peux terminer la première sans annoncer les décimales si la seconde manque. Si un calcul externe produit une approximation, sa validité doit être vérifiée par une preuve ne dépendant pas de Lean.ofReduceBool.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-23"></a>

## Mission 23 — Équations DLR pour les limites bulk

**Sources :** Section 11(1), résultat cité de Leblé.

**Prérequis de travail :** 01, 05, 08 ; lecture primaire ; inventaire 18.

**Destination :** Entrée complémentaire : propriété DLR, sans unicité.

### Prompt autonome à copier

```text
MISSION 23 — ÉQUATIONS DLR POUR LES LIMITES BULK

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise la propriété DLR des limites bulk mentionnée en section 11(1). C’est un résultat cité : le survey n’en donne pas à lui seul une preuve détaillée. Consulte la source primaire identifiée dans les références locales et développe les briques manquantes.

CIBLES
1. Tribu extérieure d’un domaine borné et conditionnement de la configuration intérieure.
2. Spécification de Gibbs locale adaptée à l’interaction logarithmique longue portée : terme intérieur, interaction extérieure correctement renormalisée, admissibilité de la frontière et normalisation.
3. Mesurabilité et existence de la spécification sur un ensemble de probabilité un.
4. Identité DLR sous toute limite bulk couverte par le résultat source, avec hypothèses et convention canonique ou grand canonique exactes.

MÉTHODE
Ne définis pas la spécification par « la loi conditionnelle de X » : ce serait tautologique et ne prouverait pas son expression de Gibbs. Établis la formule concrète et le traitement de l’interaction avec une infinité de points.

Si la rigidité fixe le nombre intérieur, précise son rôle et la dépendance vis-à-vis de la mission 09. Vérifie les conditions sur les régions, les bords et les observables test. Démontre le passage du modèle fini à la limite au lieu de supposer la continuité d’une énergie extérieure divergente.

Ne présente pas les identités de flot de la mission 07 comme équivalentes à DLR sans démontrer cette implication. Ne revendique aucune unicité de la mesure de Gibbs ou des limites bulk.

SORTIE SPÉCIFIQUE
Le registre doit indiquer quelles preuves proviennent du survey, quelles constructions nouvelles sont nécessaires et quels lemmes de la référence primaire sont désormais formalisés. Une interface conditionnelle de spécification ne suffit pas à annoncer DLR pour le gaz concret.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-24"></a>

## Mission 24 — CLT simultané en volume fini

**Sources :** Section 11(2), prolongement cité du théorème C.

**Prérequis de travail :** 05–08, 11 ; analyse supplémentaire et sources primaires ; inventaire 18.

**Destination :** Entrée complémentaire : CLT mésoscopique fini.

### Prompt autonome à copier

```text
MISSION 24 — CLT SIMULTANÉ EN VOLUME FINI

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise un CLT simultané pour les statistiques lisses du gaz fini, en distinguant ce résultat du CLT dans une limite bulk déjà établi en mission 11.

PREMIÈRE ÉTAPE
Extrais des références primaires citées la plage exacte d’échelles R_N, les conditions sur les centres, les régularités des tests, le centrage, les conditions de bord et les valeurs de β. Écris l’objectif précis et compare-le à la présentation du survey. N’annonce pas « toute suite R_N→∞ » sans ses restrictions de support et d’échelle.

ROUTES À ÉVALUER
- Contrôle direct de l’erreur mixte de stress dans l’équation de Stein de la mission 07.
- Contrôle de la réponse moyenne sous perturbation neutre du fond.

Choisis une route avec une preuve complète et développe les estimations manquantes. La stationnarité obtenue après N→∞ ne suffit pas : il faut une erreur quantitative le long de la suite finie étudiée.

CIBLES
Convergence scalaire, convergence jointe si la source les annonce, variance limite et terme de centrage exact. Les convergences de covariances requièrent un contrôle supplémentaire des moments, pas seulement la convergence en loi.

VIGILANCES
Ne prétends pas intervertir les limites par un argument diagonal sans estimation uniforme. Ne transpose pas au modèle à confinement dur un résultat formulé pour un potentiel externe différent sans preuve de correspondance.

Si la route nécessite un transport anisotrope ou un développement plus fin absent du projet, formalise cette brique et documente son coût ; ne la transforme pas en hypothèse cachée. Une réduction à un lemme de cancellation non démontré doit être nommée comme telle et ne constitue pas l’entrée concrète finale.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-25"></a>

## Mission 25 — Fonds non constants et rescalings locaux

**Sources :** Section 11(3) : lois locales, libre énergie et fluctuations inhomogènes.

**Prérequis de travail :** 01–14 selon la conclusion ; inventaire 18.

**Destination :** Entrées complémentaires par régime et niveau de régularité.

### Prompt autonome à copier

```text
MISSION 25 — FONDS NON CONSTANTS ET RESCALINGS LOCAUX

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les extensions à fond neutralisant non constant mentionnées en section 11(3), en séparant les niveaux d’hypothèses nécessaires.

ÉTAPES
1. Définis la famille de densités μ_N, leur masse, les bornes uniformes strictement positives et le modèle de Gibbs concret associé.
2. Examine chaque usage du fond quadratique et de Newton dans les preuves existantes. L’extension ne peut pas se réduire à remplacer le symbole 1 par μ_N.
3. Prouve les lois locales sous les hypothèses réellement suffisantes, en conservant l’uniformité des constantes.
4. Formalise le rescaling spatial et sa correction d’énergie et d’entropie. Dérive le terme de libre énergie annoncé en section 11 au lieu d’en recopier le coefficient.
5. Sous les hypothèses de régularité appropriées à un point bulk, traite les limites locales et les conclusions de stationnarité/hyperuniformité après renormalisation de densité.
6. Sépare la fluctuation GFF et le décalage de moyenne inhomogène, qui demandent leurs propres régularités et références.

VIGILANCES
La borne mesurable 0<m≤μ_N≤Λ n’implique ni continuité au centre ni convergence du fond après zoom. Fais apparaître ces différences dans les énoncés.

Ne suppose pas de symétrie radiale dans un fond général. Vérifie le sort des arguments Swiss-cheese et du contrôle des termes du fond. Les limites en L² et les termes ∫μ log μ exigent leur domaine et leurs preuves de convergence.

SORTIE SPÉCIFIQUE
Termine un premier bloc cohérent — par exemple les lois locales — avant de présenter un résultat global. Utilise des configurations distinctes si les hypothèses des lois locales, de la thermodynamique et du CLT diffèrent. N’annonce pas une extension intégrale du survey tant que les trois niveaux ne sont pas prouvés.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-26"></a>

## Mission 26 — Principe complet de grandes déviations et libre énergie raffinée

**Sources :** Section 11(4), résultats cités au-delà de D et E.

**Prérequis de travail :** 12–14, 20 ; sources primaires et constructions supplémentaires ; inventaire 18.

**Destination :** Deux sous-projets distincts : LDP complet et développement raffiné.

### Prompt autonome à copier

```text
MISSION 26 — PRINCIPE COMPLET DE GRANDES DÉVIATIONS ET LIBRE ÉNERGIE RAFFINÉE

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Prépare deux sous-projets séparés pour les résultats cités en section 11(4) : principe complet de grandes déviations à β fixé et développement de libre énergie au-delà de l’ordre extensif. Ne les confonds pas avec D et E.

SOUS-PROJET A — PRINCIPE COMPLET
1. Fixe l’espace topologique exact, la normalisation du taux et sa propriété de bon taux.
2. Réutilise la borne supérieure de mission 20 si son périmètre convient.
3. Construis les suites ou familles de récupération pour les ouverts autour de processus non minimisants, pas seulement autour des états d’équilibre.
4. Développe le pavage multi-boîtes, les colliers requis, le contrôle d’entropie et les coûts de raccordement.
5. Démontre la borne inférieure et assemble le principe complet avec la source primaire exacte.

SOUS-PROJET B — LIBRE ÉNERGIE RAFFINÉE
Commence par extraire un énoncé précis d’une référence primaire : modèle, potentiel, régularité, géométrie du bord, plage de β et termes en log N ou O(1). Compare ces hypothèses au modèle du survey. Formalise les transports et estimations supplémentaires nécessaires avant d’annoncer les coefficients.

EXÉCUTION
Traite d’abord A. Crée un handoff distinct pour B s’il n’est pas encore engagé. Les deux sous-projets ont des configurations séparées et des statuts indépendants ; ne multiplie pas les déclarations conditionnelles pour simuler leur achèvement.

VIGILANCES
La seule connaissance du minimum de F_β ne donne ni la borne inférieure d’un LDP autour de tout processus ni un développement de la partition à précision o(1). Les sources citées peuvent traiter un modèle ou une normalisation différents ; prouve les conversions.

Si un théorème source n’est pas accessible ou si son énoncé ne correspond pas au modèle courant, note précisément cette limite et termine les briques indépendantes. Ne recopie pas un résultat bibliographique comme axiome.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

<a id="mission-27"></a>

## Mission 27 — Calculs harmoniques et limites de leur interprétation

**Sources :** Section 11(6) : phonons, cisaillement et déplacements.

**Prérequis de travail :** 16, 18 ; définition d’un modèle linéarisé et sources primaires.

**Destination :** Complément sur le modèle harmonique ; aucune cristallisation finie revendiquée.

### Prompt autonome à copier

```text
MISSION 27 — CALCULS HARMONIQUES ET LIMITES DE LEUR INTERPRÉTATION

CONTEXTE ET PÉRIMÈTRE
Tu es lancé à la racine du projet contenant Lean, LaTeX, survey et site web. Repère le dossier Lean existant et sa casse réelle. Lis les sources locales du survey pour les énoncés exacts. Tu peux lire tout le projet, mais modifie uniquement ce dossier Lean ; ne touche ni au LaTeX, ni aux PDF, ni au site. Respecte les changements préexistants. Ne pousse, ne soumets et n’enregistre rien.

Lis s’ils existent les fichiers Lean/docs/formalization-status.md, blockers.md et survey-snapshot.md, en adaptant la casse. Ne suppose pas qu’une mission antérieure est terminée : vérifie ses déclarations et audits. Réutilise les preuves existantes. Si un prérequis manque, prouve-le dans la bibliothèque ou documente le blocage ; ne l’ajoute pas comme axiome.

MISSION
Formalise les calculs harmoniques mentionnés en section 11(6) uniquement dans un modèle linéarisé précisément défini. Ne transforme pas ces calculs en preuve de cristallisation ou de fusion du gaz de Gibbs complet.

ÉTAPES
1. Extrais les expressions exactes du spectre longitudinal, transverse et du module de cisaillement dans le LaTeX. Identifie les sources et normalisations ; le texte de perspective n’est pas une preuve suffisante.
2. Définis le système harmonique : volume fini périodique ou modèle infini, déplacements, contrainte sur le mode nul et procédure de limite thermodynamique.
3. Démontre la formule de Hessien, les sommes de réseau et leurs convergences ou renormalisations.
4. Dérive la matrice dynamique et les asymptotiques de faible fréquence avec un reste quantifié.
5. Si tu établis une croissance logarithmique des fluctuations de déplacement, précise le champ gaussien concerné, l’observable et le sens des limites.

VIGILANCES
Une prédiction harmonique n’est pas un théorème sur la mesure non linéaire. Les défauts, dislocations et termes anharmoniques ne peuvent pas être ignorés dans un énoncé sur le gaz complet.

Les coefficients numériques ou exacts annoncés doivent être dérivés avec les mêmes conventions que l’énergie du projet. Si la formule source est erronée ou incomplète, documente le problème et conserve l’énoncé exact du résultat réellement prouvé dans le modèle choisi.

SORTIE SPÉCIFIQUE
Une éventuelle entrée Palomar mentionne explicitement le caractère harmonique du modèle. La cristallisation à température finie, l’ordre orientationnel et le scénario de fusion restent hors de cette mission.

EXIGENCES DE PREUVE ET DE LIVRAISON
Ne change pas les hypothèses, les quantificateurs, les domaines ou les normalisations du résultat annoncé pour faciliter la preuve. Aucune dépendance transitive des preuves finales à sorryAx, Lean.ofReduceBool ou un axiome personnalisé ; seuls propext, Classical.choice et Quot.sound sont permis au plus. Pas de native_decide ni decide +native dans la chaîne finale. Les trous intentionnels de Challenge sont isolés et jamais importés dans les preuves.

Pour un bloc assez substantiel à publier, prépare dans le dossier Lean son Challenge indépendant, sa Solution, une configuration Comparator et les métadonnées de portée exacte. Consulte les règles actuelles : https://palomar-registry.org/how-to-submit et https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md ; utilise https://github.com/PalomarRegistry/PalomarTemplate pour les formats. N’invente pas les schémas. Le Challenge doit respecter les imports autorisés et rester court ; la Solution peut réutiliser la bibliothèque prouvée. Les fondations seules peuvent rester des modules partagés plutôt qu’une entrée artificielle.

Compile les cibles modifiées, audite les axiomes des conclusions, exécute Comparator si la configuration est prête et indique les contrôles réellement passés. La vérification locale ne remplace pas le workflow officiel complet. Documente les opérations hors du dossier Lean sans les appliquer.

Actualise le registre : résultat source → déclaration → preuve → hypothèses → configuration → statut. Si la session doit être reprise, écris un handoff dans Lean/docs/handoffs/ avec commandes, acquis et prochain objectif précis. Fournis un bilan honnête des preuves achevées, blocages et fichiers modifiés. Une interface conditionnelle n’est jamais présentée comme une formalisation achevée du modèle concret.
```

## Matrice de couverture de référence

Cette matrice complète l’index. La mission 00 doit la vérifier contre le LaTeX local et l’enrichir de chaque équation utilisée comme résultat autonome. Les correspondances ne signifient pas que les preuves sont déjà écrites.

| Résultat du survey | Mission principale | Compléments requis |
|---|---|---|
| Définitions du modèle, statistiques, corrélations et partitions | 01 | 02 pour les champs et identités. |
| Théorème A, (2.1)–(2.6) ; corollaire 2.1 | 05 | 01–04. |
| Théorème B : borne finie (2.7) | 10 | 05, 07, 08. |
| Théorème B : tension, simplicité, stationnarité, intensité | 08 | 01, 05–07. |
| Théorème B : variance périmétrique et rigidité | 09 | Application aux objets construits en 08. |
| Théorème C : CLT scalaire, joint et covariances | 11 | Stress, Stein, limites bulk et convergence en loi. |
| Théorème D : limite thermodynamique et expansion extensive | 12 | Cellules, Newton et Gibbs fini. |
| Définition 2.2 de l’énergie renormalisée | 13 | Palm, noyau de chaleur et valeurs étendues. |
| Théorème E : principe variationnel, compacité et limites empiriques | 14 | 12 et 13, récupération par colliers. |
| Théorème F : identité des minimiseurs (2.16) | 16 | C.1, énergie, cas d’égalité et désintégration. |
| Théorème F : refroidissement et concentration (2.17) | 17 | 12–14 et 16. |
| Lemme 3.1 ; (3.1)–(3.4) | 03 | 01–02. |
| Lemme 3.2, lemme 3.3, proposition 3.4 | 05 | Après la descente, pas avant. |
| (4.1)–(4.5), lemme 4.1 | 02 | Troncature fixe/adaptative et Thomson. |
| Lemme 4.2, lemme 4.3, lemme 4.4, lemme 4.5 | 04 | Construction et sélection mesurables. |
| Proposition 5.1 ; (5.1)–(5.3) | 05 | Initialisation et itération. |
| Lemme 6.1 ; (6.1)–(6.2) | 12 | Fubini, neutralité et facteurs combinatoires. |
| Lemme 7.1 et annexe B | 13 | Toutes les parties, y compris normalisations et semi-continuité. |
| Proposition 7.2 | 16 | Minimum et classification complète. |
| (7.6)–(7.9), processus empirique et récupération | 14 | Distinguer objets aléatoires et moyennes. |
| (7.10), essais triangulaires | 17 | Uniformité dans les paramètres. |
| Lemme 8.1, lemme 8.2, lemme 8.3 | 06 | Identités et variations déterministes. |
| Lemme 8.4 ; (8.10)–(8.15) | 07 | Prolongements aux observables non bornées si nécessaires. |
| Proposition 9.1 ; (9.1)–(9.2) | 08 | Garder l’observable extérieure. |
| (10.1) et argument multi-échelles du CLT | 11 | Plancherel et ordre des limites. |
| Annexe A : corrélations et spectre (A.1)–(A.3) | 09 | Socle également utilisé par 13 et 16. |
| Théorème A.1 | 09 | Théorème abstrait puis application au gaz. |
| Théorème C.1, lemmes C.2–C.4, proposition C.5, lemme C.6 | 15 | Audit des noms existants et des certificats ; pas de réécriture inutile. |
| Annexe D : Minkowski | 01, 05, 07 | API partagée et lemmes d’application. |
| Annexe D : Plancherel et conventions Fourier | 02, 09, 11, 13 | Ponts exacts entre les deux conventions. |
| Annexe D : sommation de Poisson | 15, 16 | Réseau dual et covolume. |
| Annexe D : Lévy, Cramér–Wold, polarisation | 11 | Réutilisation de Mathlib si adéquate. |
| Annexe D : Gauss et Newton | 02 | Flux, singularités et traces. |
| Annexe D : Donsker–Varadhan et Gibbs | 04, 14 | Version finie avant thermodynamique ; API d’entropie générale en 14. |
| Annexe D : Fourier des disques/Bessel | 09 | Vérifier les asymptotiques imprimées et prouver la majoration nécessaire. |
| Résultats supplémentaires et perspectives de section 11 | 18, puis 20–27 | Inventaire, prompts par sujet, sources primaires et conjectures séparées. |

## Points d’audit déjà repérés à examiner, sans corriger le LaTeX ici

Ces remarques sont des **consignes de vérification**, pas un verdict sur la validité de l’ensemble du survey.

1. **Énergie négative et valeurs étendues.** Le texte annonce un minimum triangulaire négatif, tandis qu’une plage de valeurs imprimée dans le lemme 7.1 semble imposer une positivité. Vérifier la formule source et le domaine exact avant de traduire cette plage en Lean.
2. **Fourier.** L’annexe A et l’annexe C n’utilisent pas la même convention. Une même notation `Fourier` sans pont explicite peut modifier les constantes du CLT, du noyau de chaleur ou de Poisson.
3. **Bessel.** Le dernier paragraphe de D comporte des assertions d’asymptotique à vérifier ; la preuve de A.1 doit reposer sur une majoration correcte. L’oscillation ne doit pas disparaître dans une équivalence abusive.
4. **Dépendances.** Les arguments de section 3 utilisent les moments obtenus plus tard. Il faut identifier le sous-ensemble de rééchantillonnage qui n’en dépend pas pour éviter un cycle logique.
5. **Classes abstraites.** Une classe « bonnes lois locales » ou « bon processus stationnaire » peut être une interface de travail, jamais une preuve de A ou B tant que les instances concrètes ne sont pas établies.
6. **Quotients et mesurabilité.** Les configurations non étiquetées, la phase du réseau et l’orientation sont des objets mathématiques à construire, pas des choix informels d’énumération.
7. **Constantes et cas limites.** Les régimes `≪`, `O`, `o`, la marge bulk, les petits N et les restes d’aire entière demandent des énoncés quantifiés ; ne pas les supprimer pour simplifier une déclaration.
8. **Publication progressive.** Une entrée C.1 ne certifie ni la classification de 7.2 ni la concentration de F ; une entrée sur le CLT d’une limite bulk ne certifie pas un CLT simultané à N fini.

## Fiche de validation à remplir pour chaque bloc

| Champ | Valeur à renseigner par les agents |
|---|---|
| Version des sources | Commit ou empreinte, date du survey. |
| Résultats revendiqués | Liste précise des énoncés et variantes. |
| Déclarations Lean | Noms complets et fichiers. |
| Hypothèses | Correspondance au texte et différences éventuelles. |
| Fondations utilisées | Résultats Mathlib ou modules internes prouvés. |
| Complétude | Preuve concrète / réduction conditionnelle / interface / bloqué. |
| Compilation | Commande, résultat et limites de l’exécution. |
| Axiomes | Sortie de l’audit transitif pour chaque conclusion sélectionnée. |
| Comparator | Configuration, déclarations comparées et résultat réel. |
| Coût | Temps et mémoire des vérifications lourdes si mesurés. |
| Éligibilité envisagée | Entrée autonome ou intégration à un bloc plus substantiel. |
| Préflight officiel | Exécuté et résultat, ou étape encore à réaliser. |
| Hors dossier Lean | Opérations nécessaires documentées, non appliquées. |
| Reprise | Prochain objectif précis et chemin du handoff. |

La couverture totale se constate par les preuves et cette matrice, jamais par le seul nombre de fichiers créés ou le succès d’une compilation qui n’importe pas les objectifs manquants.

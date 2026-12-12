# Antériorités, portée et relecture

Recherches des 11 et 12 décembre 2026, heure de Paris.

## Question exacte

[Peng, arXiv:2612.07848](https://arxiv.org/abs/2612.07848), déposé le 4 décembre 2026, n’affiche que la version 1 lors du contrôle final. Le prénom est transcrit différemment dans la notice et le PDF. Les recherches ont couvert « Yan Peng » et « Yang Peng ».

La [conjecture (19), p. 4, après les équations (15) à (18) des pages 3 et 4](https://arxiv.org/pdf/2612.07848v1#page=4) vise les trous noirs stationnaires axisymétriques et exige une densité d’énergie comobile non négative sur l’anneau. On compare une période rapportée à l’infini à la circonférence propre de l’anneau. Une métrique statique sphérique à deux fonctions, avec une seule sphère de photons extérieure et une source effective satisfaisant cette hypothèse, suffit donc à tester l’énoncé littéral. Les [équations (6) et (7)](https://arxiv.org/pdf/2612.07848v1#page=2) de la sous-classe à une fonction sont distinctes.

## Ce qui était déjà disponible publiquement

| Texte | Contenu vérifiable et usage |
|---|---|
| [Visser, 1992, (5.5)](https://arxiv.org/pdf/hep-th/9203057#page=15) et [Macedo, Leite et Crispino, 27 novembre 2015, (50) à (52)](https://arxiv.org/pdf/1511.08781v1#page=5) | Une coquille change le rythme des horloges et le paramètre d’impact d’un anneau intérieur. Dans le régime ordinaire étudié, le décalage allonge la période. |
| [Modesto et Rachwał, v1 du 13 mai 2016, p. 21, note 11 et (115)](https://arxiv.org/pdf/1605.04173v1#page=21) | Le facteur conforme $(1+\ell^2/s^2)^2$ figure dans le texte public dès cette version. |
| [Bambi, Modesto et Rachwał, v1 du 3 novembre 2016, (21) et (46)](https://arxiv.org/pdf/1611.00865v1#page=11) et [Toshmatov et al., 2017, (4) à (6)](https://arxiv.org/pdf/1702.06855#page=2) | La géométrie conforme et l’annulation du facteur pour les rayons lumineux sont antérieures à la conjecture. La famille plus générale permet aussi $N=2$. |
| [Lan, Miao et Zang, v1 du 28 septembre 2021, annexe A.2](https://arxiv.org/pdf/2109.13556v1#page=23) et [publication du 18 mars 2022, (78)](https://link.springer.com/article/10.1140/epjc/s10052-022-10200-8#Equ78) | La correction du signe de la densité est indispensable. Les composantes mixtes vérifient $G^t{}_t=-8\pi\rho$. Le calcul du projet repart de la métrique. |
| [AlShehri, septembre 2026, théorème 1 et (31)](https://www.mdpi.com/2218-1997/12/10/292) | L’invariance optique sous changement conforme ne s’étend pas au rayon aréal. |
| [Yang et Lü, (2.2) et (2.5)](https://arxiv.org/pdf/2001.00027#page=4) et [Walia et al., v2, (5)](https://arxiv.org/pdf/2607.11840#page=3) | Les conditions d’énergie extérieures et le rôle du redécalage doivent être distingués des conditions au seul anneau. L’argument de ce dépôt intègre la masse depuis l’horizon afin d’éviter la singularité centrale. Il ne revendique pas de réfutation distincte de ces articles. |

**Déduction vérifiée ici.** Avec $z=\ell^2/(9M^2)$, la géométrie de 2016 donne $8\pi\rho(3M)=4z^2/[27M^2(1+z)^4]>0$ et $T_{\min}/L_{\rm ph}=\sqrt3/(1+z)$. À $z=8/9$, ce rapport vaut $9\sqrt3/17<1$. Le temps garde sa normalisation à l’infini, mais le rayon aréal n’est pas monotone dans tout l’extérieur. Le [calcul de courbure](check_geometry.py) confirme indépendamment les deux cas $N=1,2$ du manuscrit. L’application à (19) est une déduction de ces travaux. Leurs auteurs ne la formulent pas.

**Apport à évaluer.** La couronne lisse maintient un rayon aréal extérieur global, une masse ADM, une charge, une aire d’horizon et une circonférence photonique fixes. L’intervalle ouvert des violations d’énergie peut être choisi indépendamment du rapport. En particulier, la présence de matière exotique reste nécessaire pour ce mécanisme. La petitesse de l’intégrale sur une seule traversée radiale ne démontre aucune condition d’énergie moyennée sur les géodésiques complètes.

## Comparaison approfondie, version 1.1.0

Pour le facteur (115), $z=1$ donne exactement $\sqrt{3}/2$ et une densité positive. La limite $z\to\infty$ donne déjà un rapport arbitrairement petit. Le facteur (110) donne lui aussi cette limite. L'exposant cinq dans (117) fournit même les quatre conditions sur l'orbite pour $(\ell/(3M))^5>4$. La régularité au centre pour cet exposant impair ne fait pas partie du résultat. Ces calculs prolongent l'analyse de la géométrie des articles de 2016.

Dans ces exemples la condition nulle tangentielle échoue sur $2M<s<3M$. Le modèle à couronne permet de déplacer l'ensemble des violations au-delà de toute région finie choisie au préalable. Voir les [sections 5 et 6 du manuscrit](output/pdf/photon-ring.pdf) et la [note française](output/pdf/comparison-fr.pdf).

Les [preuves de comparaison](ConformalComparison.lean) traitent les profils et les formules réduites. Le [contrôle symbolique](check_comparison.py) relie les formules au calcul de courbure. La version 1.1.0 ajoute onze déclarations au contrôle d'axiomes. Le décompte initial ci-dessous est conservé à titre historique.

## Contrôles de recherche

- Le 11 décembre, première recherche par identifiant, DOI, titre, auteurs et formulations apparentées. [INSPIRE](https://inspirehep.net/literature/3238153), [OpenAlex](https://openalex.org/W7247755272) et [DataCite](https://api.datacite.org/dois/10.48550/arXiv.2612.07848) affichaient zéro citation indexée. Les vérifications sur HAL, Crossref, zbMATH, Zenodo, Figshare et ResearchGate n’ont pas identifié de réponse directe. Semantic Scholar a répondu HTTP 429. Les pages personnelles sont difficiles à attribuer de façon fiable.
- Le 12 décembre, nouveau contrôle de la [notice](https://arxiv.org/abs/2612.07848) et du [PDF courant](https://arxiv.org/pdf/2612.07848#page=4), puis recherches Web, littérature arXiv et GitHub. Les termes utilisés incluent « 2612.07848 », « photon-sphere circumference », « comoving energy density », « photon ring orbital period », « shadow radius photon sphere violation », « conformal Schwarzschild areal radius » et « dirty black hole thin shell redshift ».
- Sur GitHub, les recherches globales ont porté sur le code indexé, les noms et descriptions de dépôts, les commits, tickets, demandes de fusion et discussions. Les occurrences du titre exact sont des index ou résumés. L’identifiant apparaît aussi dans les fichiers de ce projet et dans des jeux de données sans rapport. Les recherches ciblées couvrent [Davis](https://github.com/1337isnot1337/solved-conjectures), [TrureTuring](https://github.com/the-omega-institute/trureturing), [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions), [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [Left to Solve](https://github.com/lefttosolve2/open-math-agents) et [math-notes](https://github.com/pmaster/math-notes). Les recherches de branches comportant « photon » ont été ciblées sur les collections voisines. Aucune collection Lean « Sniper » n’a pu être identifiée avec certitude.
- Trois résultats voisins ont été lus au-delà des index. [TrureTuring](https://github.com/the-omega-institute/trureturing/blob/main/D5/S3/Geometry/Lorentz/SchwarzschildOpticalGeodesics4D.lean) analyse le potentiel de Schwarzschild. [Logic61](https://github.com/Logic61/single-photon-sphere-deflection/blob/main/Relativity.lean) étudie les pics de déflexion associés à une seule sphère de photons. La branche principale était la seule visible, sans version publiée. [Mitty](https://github.com/bendeguz06/mitty/blob/main/problems/kerr-newman-hod-orbital-period-bound/statement.md) traite la borne de Hod en fonction de la masse dans Kerr–Newman.

Dernière actualisation le 12 décembre après la formalisation. Le titre exact a donné dix occurrences de code sur GitHub, dont neuf publiques dans des index et résumés. Les requêtes `"2612.07848" language:Lean` et `"photon ring" "comoving" language:Lean` n’ont donné aucun fichier indexé. La notice arXiv ne signale toujours que la v1. Le [rapport de contre-expertise](EXPERTISE.md) compare les définitions de la densité et les deux classes de métriques.

Aucune réponse antérieure visant explicitement (19) n’a été retrouvée au 12 décembre 2026 dans les sources consultées. Les antériorités conformes empêchent de présenter l’existence d’un exemple comme une découverte sans précédent. Les index peuvent être incomplets, les dépôts privés ne sont pas couverts de manière exhaustive et les recherches de branches et versions sont partielles. Aucune priorité mondiale, y compris pour Lean, n’est établie.

## Relecture et contrôles

| Piste | Travail et résultat | Limite ou contrôle restant |
|---|---|---|
| Géométrie et source | Astra a analysé le raccord lisse, les horizons et la source de Maxwell. Le profil retenu est linéaire en la fonction de transition. | Le prolongement conforme et la réalisation physique doivent être examinés par un spécialiste. |
| Antériorités | Un agent a retrouvé les cas conformes. Codex a contrôlé les articles et recalculé $G^t{}_t$ avec SymPy. | Les travaux non indexés peuvent échapper à ces recherches. |
| Formalisation | Version initiale 54eedbd, reconstruction de 21 modules en dossier vierge. Le calcul du tenseur depuis la métrique, le plongement à l’infini et la frontière du passé causal sont désormais vérifiés en coordonnées. Les contrôles portent sur 70 déclarations Lean et 38 identités SymPy. | Les exemples conformes antérieurs, la théorie abstraite des variétés, la réduction des plans par symétrie et les estimations intégrales restent hors Lean. |
| Contre-lecture | Un relecteur IA distinct a vérifié la note, les quantificateurs, les signes et les estimations. Les précisions sur les jonctions et les rayons aréaux ont été intégrées et relues. | Il reste à faire évaluer le manuscrit par un humain compétent en relativité générale. |

Ce document de travail n’a pas fait l’objet d’une évaluation scientifique par les pairs.
